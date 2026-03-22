package main

import (
	"context"
	"crypto/rand"
	"crypto/sha256"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"log"
	"math"
	"net/http"
	"os"
	"os/signal"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/golang-jwt/jwt/v5"
	"github.com/gorilla/websocket"
	"github.com/joho/godotenv"
	"golang.org/x/crypto/bcrypt"
)

// ==================== Models ====================

type User struct {
	ID           string    `json:"id"`
	Username     string    `json:"username"`
	Email        string    `json:"email"`
	PasswordHash string    `json:"-"`
	Rating       int       `json:"rating"`
	GamesPlayed  int       `json:"gamesPlayed"`
	GamesWon     int       `json:"gamesWon"`
	GamesLost    int       `json:"gamesLost"`
	GamesDrawn   int       `json:"gamesDrawn"`
	CreatedAt    time.Time `json:"createdAt"`
	LastLogin    time.Time `json:"lastLogin"`
}

type Room struct {
	Code      string    `json:"code"`
	Players   struct {
		White *PlayerInfo `json:"white"`
		Black *PlayerInfo `json:"black"`
	} `json:"players"`
	Board     [8][8]string `json:"board"`
	Turn      string       `json:"turn"`
	Status    string       `json:"status"`
	Moves     []MoveRecord `json:"moves"`
	CreatedAt time.Time    `json:"createdAt"`
	IsPrivate bool         `json:"isPrivate"`
	mu        sync.RWMutex
}

type PlayerInfo struct {
	UserID   string `json:"userId"`
	Username string `json:"username"`
}

type MoveRecord struct {
	From [2]int `json:"from"`
	To   [2]int `json:"to"`
	Ts   int64  `json:"ts"`
}

type GameLog struct {
	RoomCode   string                 `json:"roomCode"`
	Players    map[string]*PlayerInfo `json:"players"`
	Moves      []MoveRecord           `json:"moves"`
	Result     string                 `json:"result"`
	Winner     string                 `json:"winnerColor"`
	FinalFEN   string                 `json:"finalFen"`
	Duration   int64                  `json:"duration"`
	EndedAt    time.Time              `json:"endedAt"`
}

type LeaderboardEntry struct {
	UserID      string    `json:"userId"`
	Username    string    `json:"username"`
	Rating      int       `json:"rating"`
	LastUpdated time.Time `json:"lastUpdated"`
}

type SharedWebsite struct {
	ID        string                 `json:"id"`
	HTML      string                 `json:"html"`
	Meta      map[string]interface{} `json:"meta"`
	OwnerID   string                 `json:"ownerId"`
	Views     int                    `json:"views"`
	CreatedAt time.Time              `json:"createdAt"`
	ExpiresAt time.Time              `json:"expiresAt"`
}

type ChatEntry struct {
	Username string `json:"username"`
	Message  string `json:"message"`
	Ts       int64  `json:"ts"`
}

type Move struct {
	From [2]int `json:"from"`
	To   [2]int `json:"to"`
}

type MoveRequest struct {
	From [2]int `json:"from"`
	To   [2]int `json:"to"`
}

type ValidateMoveRequest struct {
	Board [8][8]string `json:"board"`
	Turn  string       `json:"turn"`
	From  [2]int       `json:"from"`
	To    [2]int       `json:"to"`
}

// ==================== Database ====================

type Database struct {
	Users          []User             `json:"users"`
	Rooms          []Room             `json:"rooms"`
	GameLogs       []GameLog          `json:"gameLogs"`
	Leaderboard    []LeaderboardEntry `json:"leaderboard"`
	SharedWebsites []SharedWebsite    `json:"sharedWebsites"`
	mu             sync.RWMutex
}

type DB struct {
	filePath string
	data     *Database
}

func NewDB(filePath string) *DB {
	return &DB{
		filePath: filePath,
		data:     &Database{},
	}
}

func (db *DB) Read() error {
	db.data.mu.Lock()
	defer db.data.mu.Unlock()

	file, err := os.ReadFile(db.filePath)
	if err != nil {
		if os.IsNotExist(err) {
			db.data = &Database{
				Users:          []User{},
				Rooms:          []Room{},
				GameLogs:       []GameLog{},
				Leaderboard:    []LeaderboardEntry{},
				SharedWebsites: []SharedWebsite{},
			}
			return db.Write()
		}
		return err
	}
	return json.Unmarshal(file, db.data)
}

func (db *DB) Write() error {
	db.data.mu.RLock()
	defer db.data.mu.RUnlock()

	data, err := json.MarshalIndent(db.data, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(db.filePath, data, 0644)
}

// ==================== Chess Engine ====================

type ChessEngine struct{}

func (ce *ChessEngine) InitialBoard() [8][8]string {
	return [8][8]string{
		{"r", "n", "b", "q", "k", "b", "n", "r"},
		{"p", "p", "p", "p", "p", "p", "p", "p"},
		{"", "", "", "", "", "", "", ""},
		{"", "", "", "", "", "", "", ""},
		{"", "", "", "", "", "", "", ""},
		{"", "", "", "", "", "", "", ""},
		{"P", "P", "P", "P", "P", "P", "P", "P"},
		{"R", "N", "B", "Q", "K", "B", "N", "R"},
	}
}

func (ce *ChessEngine) IsWhite(p string) bool {
	return p != "" && p == strings.ToUpper(p)
}

func (ce *ChessEngine) IsBlack(p string) bool {
	return p != "" && p == strings.ToLower(p)
}

func (ce *ChessEngine) InBounds(row, col int) bool {
	return row >= 0 && row < 8 && col >= 0 && col < 8
}

func (ce *ChessEngine) ApplyRaw(board [8][8]string, fr, fc, tr, tc int) [8][8]string {
	newBoard := board
	newBoard[tr][tc] = newBoard[fr][fc]
	newBoard[fr][fc] = ""

	// Pawn promotion
	if (newBoard[tr][tc] == "P" && tr == 0) || (newBoard[tr][tc] == "p" && tr == 7) {
		if newBoard[tr][tc] == "P" {
			newBoard[tr][tc] = "Q"
		} else {
			newBoard[tr][tc] = "q"
		}
	}
	return newBoard
}

func (ce *ChessEngine) InCheck(board [8][8]string, turn string) bool {
	king := "K"
	if turn == "black" {
		king = "k"
	}
	kr, kc := -1, -1
	for r := 0; r < 8; r++ {
		for c := 0; c < 8; c++ {
			if board[r][c] == king {
				kr, kc = r, c
				break
			}
		}
	}
	if kr < 0 {
		return true
	}

	opp := "white"
	if turn == "white" {
		opp = "black"
	}

	for r := 0; r < 8; r++ {
		for c := 0; c < 8; c++ {
			p := board[r][c]
			if p == "" {
				continue
			}
			if opp == "white" && !ce.IsWhite(p) {
				continue
			}
			if opp == "black" && !ce.IsBlack(p) {
				continue
			}
			moves := ce.PieceMoves(board, r, c, p, opp)
			for _, m := range moves {
				if m.To[0] == kr && m.To[1] == kc {
					return true
				}
			}
		}
	}
	return false
}

func (ce *ChessEngine) PieceMoves(board [8][8]string, r, c int, p, turn string) []Move {
	var moves []Move
	pt := strings.ToLower(p)
	ally := func(piece string) bool {
		if turn == "white" {
			return ce.IsWhite(piece)
		}
		return ce.IsBlack(piece)
	}

	push := func(nr, nc int) bool {
		if !ce.InBounds(nr, nc) {
			return false
		}
		if ally(board[nr][nc]) {
			return false
		}
		newBoard := ce.ApplyRaw(board, r, c, nr, nc)
		if !ce.InCheck(newBoard, turn) {
			moves = append(moves, Move{From: [2]int{r, c}, To: [2]int{nr, nc}})
		}
		return board[nr][nc] == ""
	}

	switch pt {
	case "p":
		dir := -1
		if turn == "black" {
			dir = 1
		}
		start := 6
		if turn == "black" {
			start = 1
		}
		if ce.InBounds(r+dir, c) && board[r+dir][c] == "" {
			push(r+dir, c)
			if r == start && board[r+2*dir][c] == "" {
				push(r+2*dir, c)
			}
		}
		for _, dc := range []int{-1, 1} {
			nr, nc := r+dir, c+dc
			if ce.InBounds(nr, nc) && board[nr][nc] != "" {
				if (turn == "white" && ce.IsBlack(board[nr][nc])) || (turn == "black" && ce.IsWhite(board[nr][nc])) {
					push(nr, nc)
				}
			}
		}
	case "n":
		deltas := [][2]int{{-2, -1}, {-2, 1}, {-1, -2}, {-1, 2}, {1, -2}, {1, 2}, {2, -1}, {2, 1}}
		for _, d := range deltas {
			push(r+d[0], c+d[1])
		}
	case "k":
		deltas := [][2]int{{-1, -1}, {-1, 0}, {-1, 1}, {0, -1}, {0, 1}, {1, -1}, {1, 0}, {1, 1}}
		for _, d := range deltas {
			push(r+d[0], c+d[1])
		}
	default:
		var dirs [][2]int
		switch pt {
		case "b":
			dirs = [][2]int{{-1, -1}, {-1, 1}, {1, -1}, {1, 1}}
		case "r":
			dirs = [][2]int{{-1, 0}, {1, 0}, {0, -1}, {0, 1}}
		case "q":
			dirs = [][2]int{{-1, -1}, {-1, 1}, {1, -1}, {1, 1}, {-1, 0}, {1, 0}, {0, -1}, {0, 1}}
		}
		for _, d := range dirs {
			nr, nc := r+d[0], c+d[1]
			for push(nr, nc) {
				nr += d[0]
				nc += d[1]
			}
		}
	}
	return moves
}

func (ce *ChessEngine) LegalMoves(board [8][8]string, turn string) []Move {
	var moves []Move
	for r := 0; r < 8; r++ {
		for c := 0; c < 8; c++ {
			p := board[r][c]
			if p == "" {
				continue
			}
			if turn == "white" && !ce.IsWhite(p) {
				continue
			}
			if turn == "black" && !ce.IsBlack(p) {
				continue
			}
			moves = append(moves, ce.PieceMoves(board, r, c, p, turn)...)
		}
	}
	return moves
}

func (ce *ChessEngine) ApplyMove(board [8][8]string, move Move) [8][8]string {
	return ce.ApplyRaw(board, move.From[0], move.From[1], move.To[0], move.To[1])
}

func (ce *ChessEngine) ValidateMove(board [8][8]string, turn string, from, to [2]int) bool {
	moves := ce.LegalMoves(board, turn)
	for _, m := range moves {
		if m.From[0] == from[0] && m.From[1] == from[1] &&
			m.To[0] == to[0] && m.To[1] == to[1] {
			return true
		}
	}
	return false
}

func (ce *ChessEngine) Status(board [8][8]string, turn string) string {
	moves := ce.LegalMoves(board, turn)
	if len(moves) == 0 {
		if ce.InCheck(board, turn) {
			return "checkmate"
		}
		return "stalemate"
	}
	return "playing"
}

func (ce *ChessEngine) BoardToFEN(board [8][8]string, turn string, moveNum int) string {
	var rows []string
	for _, row := range board {
		var sb strings.Builder
		empty := 0
		for _, sq := range row {
			if sq == "" {
				empty++
			} else {
				if empty > 0 {
					sb.WriteString(strconv.Itoa(empty))
					empty = 0
				}
				sb.WriteString(sq)
			}
		}
		if empty > 0 {
			sb.WriteString(strconv.Itoa(empty))
		}
		rows = append(rows, sb.String())
	}
	return strings.Join(rows, "/") + " " + turn[0:1] + " - - 0 " + strconv.Itoa(moveNum)
}

// ==================== Server ====================

type Server struct {
	db          *DB
	rooms       map[string]*Room
	chatStore   map[string][]ChatEntry
	userRooms   map[string]string // userID -> roomCode
	moveTimes   map[string]*MoveTime
	users       map[string]*websocket.Conn // userID -> ws
	wsClients   map[*websocket.Conn]string // ws -> userID
	engine      *ChessEngine
	jwtSecret   []byte
	encKey      []byte
	upgrader    websocket.Upgrader
	mu          sync.RWMutex
}

type MoveTime struct {
	LastMove    int64
	Count       int
	WindowStart int64
}

func NewServer(db *DB, jwtSecret, encKey []byte) *Server {
	return &Server{
		db:        db,
		rooms:     make(map[string]*Room),
		chatStore: make(map[string][]ChatEntry),
		userRooms: make(map[string]string),
		moveTimes: make(map[string]*MoveTime),
		users:     make(map[string]*websocket.Conn),
		wsClients: make(map[*websocket.Conn]string),
		engine:    &ChessEngine{},
		jwtSecret: jwtSecret,
		encKey:    encKey,
		upgrader: websocket.Upgrader{
			CheckOrigin: func(r *http.Request) bool { return true },
		},
	}
}

func (s *Server) generateRoomCode() string {
	const chars = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"
	for {
		code := make([]byte, 6)
		for i := range code {
			code[i] = chars[randInt(len(chars))]
		}
		if _, exists := s.rooms[string(code)]; !exists {
			return string(code)
		}
	}
}

func randInt(max int) int {
	b := make([]byte, 1)
	rand.Read(b)
	return int(b[0]) % max
}

func (s *Server) createRoom(host *PlayerInfo, isPrivate bool) string {
	code := s.generateRoomCode()
	room := &Room{
		Code:      code,
		Board:     s.engine.InitialBoard(),
		Turn:      "white",
		Status:    "waiting",
		Moves:     []MoveRecord{},
		CreatedAt: time.Now(),
		IsPrivate: isPrivate,
	}
	room.Players.White = host
	s.mu.Lock()
	s.rooms[code] = room
	s.userRooms[host.UserID] = code
	s.mu.Unlock()
	return code
}

func (s *Server) joinRoom(code string, player *PlayerInfo) error {
	s.mu.Lock()
	defer s.mu.Unlock()

	room, exists := s.rooms[code]
	if !exists {
		return fmt.Errorf("room not found")
	}
	if room.Status != "waiting" {
		return fmt.Errorf("room full or finished")
	}
	if room.Players.White != nil && room.Players.White.UserID == player.UserID {
		return fmt.Errorf("already in room")
	}
	room.Players.Black = player
	room.Status = "playing"
	s.userRooms[player.UserID] = code
	return nil
}

func (s *Server) antiCheatOK(userID string) bool {
	s.mu.Lock()
	defer s.mu.Unlock()

	now := time.Now().UnixMilli()
	t, exists := s.moveTimes[userID]
	if !exists {
		t = &MoveTime{WindowStart: now}
		s.moveTimes[userID] = t
	}
	if now-t.WindowStart > 1000 {
		t.Count = 0
		t.WindowStart = now
	}
	if now-t.LastMove < 500 || t.Count >= 3 {
		return false
	}
	t.LastMove = now
	t.Count++
	return true
}

func (s *Server) updateElo(winnerID, loserID string, isDraw bool) {
	s.db.data.mu.Lock()
	defer s.db.data.mu.Unlock()

	var winner, loser *User
	for i := range s.db.data.Users {
		if s.db.data.Users[i].ID == winnerID {
			winner = &s.db.data.Users[i]
		}
		if s.db.data.Users[i].ID == loserID {
			loser = &s.db.data.Users[i]
		}
	}
	if winner == nil || loser == nil {
		return
	}

	if isDraw {
		winner.Rating = max(800, winner.Rating+2)
		loser.Rating = max(800, loser.Rating-2)
		winner.GamesDrawn++
		loser.GamesDrawn++
	} else {
		winner.Rating = max(800, winner.Rating+10)
		loser.Rating = max(800, loser.Rating-10)
		winner.GamesWon++
		loser.GamesLost++
	}
	winner.GamesPlayed++
	loser.GamesPlayed++
}

func max(a, b int) int {
	if a > b {
		return a
	}
	return b
}

func (s *Server) endGame(code, result, winnerColor string) error {
	s.mu.Lock()
	room, exists := s.rooms[code]
	if !exists {
		s.mu.Unlock()
		return nil
	}
	room.Status = "finished"

	// Save game log
	gameLog := GameLog{
		RoomCode: code,
		Players: map[string]*PlayerInfo{
			"white": room.Players.White,
			"black": room.Players.Black,
		},
		Moves:      room.Moves,
		Result:     result,
		Winner:     winnerColor,
		FinalFEN:   s.engine.BoardToFEN(room.Board, room.Turn, len(room.Moves)+1),
		Duration:   time.Since(room.CreatedAt).Milliseconds(),
		EndedAt:    time.Now(),
	}
	s.db.data.mu.Lock()
	s.db.data.GameLogs = append(s.db.data.GameLogs, gameLog)

	// Update ELO
	if winnerColor != "" && room.Players.White != nil && room.Players.Black != nil {
		winnerID := room.Players.White.UserID
		loserID := room.Players.Black.UserID
		if winnerColor == "black" {
			winnerID, loserID = loserID, winnerID
		}
		s.updateElo(winnerID, loserID, result == "draw")
	}

	// Update leaderboard
	for _, side := range []string{"white", "black"} {
		var player *PlayerInfo
		if side == "white" {
			player = room.Players.White
		} else {
			player = room.Players.Black
		}
		if player == nil {
			continue
		}
		var user *User
		for i := range s.db.data.Users {
			if s.db.data.Users[i].ID == player.UserID {
				user = &s.db.data.Users[i]
				break
			}
		}
		if user == nil {
			continue
		}
		found := false
		for i := range s.db.data.Leaderboard {
			if s.db.data.Leaderboard[i].UserID == player.UserID {
				s.db.data.Leaderboard[i].Rating = user.Rating
				s.db.data.Leaderboard[i].LastUpdated = time.Now()
				found = true
				break
			}
		}
		if !found {
			s.db.data.Leaderboard = append(s.db.data.Leaderboard, LeaderboardEntry{
				UserID:      player.UserID,
				Username:    user.Username,
				Rating:      user.Rating,
				LastUpdated: time.Now(),
			})
		}
	}
	s.db.data.mu.Unlock()

	// Clean up
	delete(s.chatStore, code)
	for _, side := range []string{"white", "black"} {
		var player *PlayerInfo
		if side == "white" {
			player = room.Players.White
		} else {
			player = room.Players.Black
		}
		if player != nil {
			delete(s.userRooms, player.UserID)
		}
	}
	delete(s.rooms, code)
	s.mu.Unlock()

	// Broadcast game over
	s.broadcastToRoom(code, map[string]interface{}{
		"type":        "game_over",
		"result":      result,
		"winnerColor": winnerColor,
	})

	return s.db.Write()
}

func (s *Server) broadcastToRoom(code string, msg interface{}) {
	s.mu.RLock()
	room, exists := s.rooms[code]
	if !exists {
		s.mu.RUnlock()
		return
	}
	var whiteConn, blackConn *websocket.Conn
	if room.Players.White != nil {
		whiteConn = s.users[room.Players.White.UserID]
	}
	if room.Players.Black != nil {
		blackConn = s.users[room.Players.Black.UserID]
	}
	s.mu.RUnlock()

	data, _ := json.Marshal(msg)
	if whiteConn != nil {
		whiteConn.WriteMessage(websocket.TextMessage, data)
	}
	if blackConn != nil {
		blackConn.WriteMessage(websocket.TextMessage, data)
	}
}

func (s *Server) sendToUser(userID string, msg interface{}) {
	s.mu.RLock()
	conn := s.users[userID]
	s.mu.RUnlock()
	if conn != nil {
		data, _ := json.Marshal(msg)
		conn.WriteMessage(websocket.TextMessage, data)
	}
}

// ==================== Handlers ====================

func (s *Server) handleWebSocket(w http.ResponseWriter, r *http.Request) {
	conn, err := s.upgrader.Upgrade(w, r, nil)
	if err != nil {
		log.Printf("WebSocket upgrade error: %v", err)
		return
	}
	defer conn.Close()

	var userID string
	var username string

	for {
		var msg map[string]interface{}
		err := conn.ReadJSON(&msg)
		if err != nil {
			break
		}

		msgType, ok := msg["type"].(string)
		if !ok {
			continue
		}

		switch msgType {
		case "authenticate":
			token, ok := msg["token"].(string)
			if !ok {
				s.sendError(conn, "invalid token format")
				continue
			}
			claims := &jwt.MapClaims{}
			_, err := jwt.ParseWithClaims(token, claims, func(token *jwt.Token) (interface{}, error) {
				return s.jwtSecret, nil
			})
			if err != nil {
				s.sendError(conn, "invalid token")
				continue
			}
			userID = (*claims)["id"].(string)
			username = (*claims)["username"].(string)

			s.mu.Lock()
			s.users[userID] = conn
			s.wsClients[conn] = userID
			s.mu.Unlock()

			s.sendToUser(userID, map[string]interface{}{
				"type":     "authenticated",
				"username": username,
			})

		case "create_room":
			if userID == "" {
				s.sendError(conn, "not authenticated")
				continue
			}
			isPrivate, _ := msg["private"].(bool)
			s.mu.Lock()
			if oldCode, exists := s.userRooms[userID]; exists {
				if room, ok := s.rooms[oldCode]; ok && room.Status == "playing" {
					winnerColor := "white"
					if room.Players.Black != nil && room.Players.Black.UserID == userID {
						winnerColor = "black"
					}
					s.mu.Unlock()
					go s.endGame(oldCode, "abandoned", winnerColor)
					s.mu.Lock()
				}
			}
			s.mu.Unlock()

			code := s.createRoom(&PlayerInfo{UserID: userID, Username: username}, isPrivate)
			s.sendToUser(userID, map[string]interface{}{
				"type":  "room_created",
				"code":  code,
				"color": "white",
			})

		case "join_room":
			if userID == "" {
				s.sendError(conn, "not authenticated")
				continue
			}
			code, ok := msg["code"].(string)
			if !ok {
				s.sendError(conn, "room code required")
				continue
			}
			err := s.joinRoom(code, &PlayerInfo{UserID: userID, Username: username})
			if err != nil {
				s.sendError(conn, err.Error())
				continue
			}
			s.mu.RLock()
			opponent := ""
			if s.rooms[code].Players.White != nil {
				opponent = s.rooms[code].Players.White.Username
			}
			s.mu.RUnlock()
			s.sendToUser(userID, map[string]interface{}{
				"type":     "room_joined",
				"code":     code,
				"color":    "black",
				"opponent": opponent,
			})
			s.mu.RLock()
			board := s.rooms[code].Board
			white := s.rooms[code].Players.White.Username
			black := username
			s.mu.RUnlock()
			s.broadcastToRoom(code, map[string]interface{}{
				"type":  "game_start",
				"board": board,
				"white": white,
				"black": black,
			})

		case "make_move":
			if userID == "" {
				s.sendError(conn, "not authenticated")
				continue
			}
			s.mu.RLock()
			code, exists := s.userRooms[userID]
			if !exists {
				s.mu.RUnlock()
				s.sendError(conn, "not in a room")
				continue
			}
			room, ok := s.rooms[code]
			if !ok || room.Status != "playing" {
				s.mu.RUnlock()
				s.sendError(conn, "not in active game")
				continue
			}
			myColor := "white"
			if room.Players.Black != nil && room.Players.Black.UserID == userID {
				myColor = "black"
			}
			if room.Turn != myColor {
				s.mu.RUnlock()
				s.sendError(conn, "not your turn")
				continue
			}
			s.mu.RUnlock()

			if !s.antiCheatOK(userID) {
				s.sendError(conn, "slow down")
				continue
			}

			fromRaw, ok := msg["from"].([]interface{})
			if !ok || len(fromRaw) != 2 {
				s.sendError(conn, "invalid from coordinate")
				continue
			}
			toRaw, ok := msg["to"].([]interface{})
			if !ok || len(toRaw) != 2 {
				s.sendError(conn, "invalid to coordinate")
				continue
			}
			from := [2]int{int(fromRaw[0].(float64)), int(fromRaw[1].(float64))}
			to := [2]int{int(toRaw[0].(float64)), int(toRaw[1].(float64))}

			s.mu.Lock()
			room = s.rooms[code]
			if !s.engine.ValidateMove(room.Board, room.Turn, from, to) {
				s.mu.Unlock()
				s.sendError(conn, "illegal move")
				continue
			}
			room.Board = s.engine.ApplyMove(room.Board, Move{From: from, To: to})
			room.Moves = append(room.Moves, MoveRecord{From: from, To: to, Ts: time.Now().UnixMilli()})
			if room.Turn == "white" {
				room.Turn = "black"
			} else {
				room.Turn = "white"
			}
			status := s.engine.Status(room.Board, room.Turn)
			boardCopy := room.Board
			turnCopy := room.Turn
			s.mu.Unlock()

			s.broadcastToRoom(code, map[string]interface{}{
				"type":   "move_made",
				"from":   from,
				"to":     to,
				"board":  boardCopy,
				"turn":   turnCopy,
				"status": status,
			})

			if status == "checkmate" {
				go s.endGame(code, "checkmate", myColor)
			} else if status == "stalemate" {
				go s.endGame(code, "stalemate", "")
			}

		case "chat_message":
			if userID == "" {
				s.sendError(conn, "not authenticated")
				continue
			}
			s.mu.RLock()
			code, exists := s.userRooms[userID]
			if !exists {
				s.mu.RUnlock()
				s.sendError(conn, "not in a room")
				continue
			}
			room, ok := s.rooms[code]
			if !ok || room.Status == "finished" {
				s.mu.RUnlock()
				s.sendError(conn, "not in active game")
				continue
			}
			s.mu.RUnlock()

			message, ok := msg["message"].(string)
			if !ok {
				continue
			}
			if len(message) > 200 {
				message = message[:200]
			}
			message = strings.TrimSpace(message)
			if message == "" {
				continue
			}
			entry := ChatEntry{
				Username: username,
				Message:  message,
				Ts:       time.Now().UnixMilli(),
			}
			s.mu.Lock()
			s.chatStore[code] = append(s.chatStore[code], entry)
			s.mu.Unlock()
			s.broadcastToRoom(code, map[string]interface{}{
				"type":     "chat_message",
				"username": username,
				"message":  message,
				"ts":       entry.Ts,
			})

		case "get_room_info":
			if userID == "" {
				s.sendError(conn, "not authenticated")
				continue
			}
			s.mu.RLock()
			code, exists := s.userRooms[userID]
			if !exists {
				s.mu.RUnlock()
				s.sendError(conn, "not in a room")
				continue
			}
			room, ok := s.rooms[code]
			if !ok {
				s.mu.RUnlock()
				s.sendError(conn, "room not found")
				continue
			}
			chat := s.chatStore[code]
			s.mu.RUnlock()

			whiteName := ""
			if room.Players.White != nil {
				whiteName = room.Players.White.Username
			}
			blackName := ""
			if room.Players.Black != nil {
				blackName = room.Players.Black.Username
			}
			s.sendToUser(userID, map[string]interface{}{
				"type":      "room_info",
				"code":      room.Code,
				"board":     room.Board,
				"turn":      room.Turn,
				"status":    room.Status,
				"white":     whiteName,
				"black":     blackName,
				"chat":      chat,
				"moveCount": len(room.Moves),
			})

		case "leave_room":
			if userID == "" {
				continue
			}
			s.mu.RLock()
			code, exists := s.userRooms[userID]
			s.mu.RUnlock()
			if !exists {
				continue
			}
			s.mu.Lock()
			room, ok := s.rooms[code]
			if ok && room.Status == "playing" {
				myColor := "white"
				if room.Players.Black != nil && room.Players.Black.UserID == userID {
					myColor = "black"
				}
				winnerColor := "white"
				if myColor == "white" {
					winnerColor = "black"
				}
				s.mu.Unlock()
				go s.endGame(code, "resignation", winnerColor)
				s.mu.Lock()
			} else if ok {
				delete(s.chatStore, code)
				delete(s.userRooms, userID)
				delete(s.rooms, code)
			}
			s.mu.Unlock()
			s.sendToUser(userID, map[string]interface{}{
				"type": "left_room",
			})

		case "resign":
			if userID == "" {
				continue
			}
			s.mu.RLock()
			code, exists := s.userRooms[userID]
			if !exists {
				s.mu.RUnlock()
				continue
			}
			room, ok := s.rooms[code]
			if !ok || room.Status != "playing" {
				s.mu.RUnlock()
				continue
			}
			myColor := "white"
			if room.Players.Black != nil && room.Players.Black.UserID == userID {
				myColor = "black"
			}
			s.mu.RUnlock()
			winnerColor := "white"
			if myColor == "white" {
				winnerColor = "black"
			}
			go s.endGame(code, "resignation", winnerColor)

		case "offer_draw":
			if userID == "" {
				continue
			}
			s.mu.RLock()
			code, exists := s.userRooms[userID]
			s.mu.RUnlock()
			if exists {
				s.broadcastToRoom(code, map[string]interface{}{
					"type": "draw_offered",
					"by":   username,
				})
			}

		case "accept_draw":
			if userID == "" {
				continue
			}
			s.mu.RLock()
			code, exists := s.userRooms[userID]
			if !exists {
				s.mu.RUnlock()
				continue
			}
			room, ok := s.rooms[code]
			s.mu.RUnlock()
			if ok && room.Status == "playing" {
				go s.endGame(code, "draw", "")
			}
		}
	}

	// Clean up on disconnect
	s.mu.Lock()
	if userID != "" {
		if code, exists := s.userRooms[userID]; exists {
			if room, ok := s.rooms[code]; ok && room.Status == "playing" {
				myColor := "white"
				if room.Players.Black != nil && room.Players.Black.UserID == userID {
					myColor = "black"
				}
				winnerColor := "white"
				if myColor == "white" {
					winnerColor = "black"
				}
				go s.endGame(code, "disconnect", winnerColor)
			}
		}
		delete(s.users, userID)
		delete(s.userRooms, userID)
	}
	delete(s.wsClients, conn)
	s.mu.Unlock()
}

func (s *Server) sendError(conn *websocket.Conn, msg string) {
	data, _ := json.Marshal(map[string]interface{}{
		"type": "error",
		"msg":  msg,
	})
	conn.WriteMessage(websocket.TextMessage, data)
}

func (s *Server) handleRegister(w http.ResponseWriter, r *http.Request) {
	var req struct {
		Username string `json:"username"`
		Password string `json:"password"`
		Email    string `json:"email"`
	}
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		http.Error(w, "Invalid request", http.StatusBadRequest)
		return
	}
	if req.Username == "" || req.Password == "" {
		http.Error(w, "Username and password required", http.StatusBadRequest)
		return
	}

	s.db.data.mu.Lock()
	for _, u := range s.db.data.Users {
		if u.Username == req.Username {
			s.db.data.mu.Unlock()
			http.Error(w, "Username taken", http.StatusConflict)
			return
		}
	}

	hash, err := bcrypt.GenerateFromPassword([]byte(req.Password), 10)
	if err != nil {
		s.db.data.mu.Unlock()
		http.Error(w, "Server error", http.StatusInternalServerError)
		return
	}

	user := User{
		ID:           generateID(),
		Username:     req.Username,
		Email:        req.Email,
		PasswordHash: string(hash),
		Rating:       1200,
		GamesPlayed:  0,
		GamesWon:     0,
		GamesLost:    0,
		GamesDrawn:   0,
		CreatedAt:    time.Now(),
		LastLogin:    time.Now(),
	}
	s.db.data.Users = append(s.db.data.Users, user)
	s.db.data.mu.Unlock()
	s.db.Write()

	token := jwt.NewWithClaims(jwt.SigningMethodHS256, jwt.MapClaims{
		"id":       user.ID,
		"username": user.Username,
		"exp":      time.Now().Add(7 * 24 * time.Hour).Unix(),
	})
	tokenString, _ := token.SignedString(s.jwtSecret)

	json.NewEncoder(w).Encode(map[string]interface{}{
		"token":    tokenString,
		"username": user.Username,
		"rating":   user.Rating,
	})
}

func (s *Server) handleLogin(w http.ResponseWriter, r *http.Request) {
	var req struct {
		Username string `json:"username"`
		Password string `json:"password"`
	}
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		http.Error(w, "Invalid request", http.StatusBadRequest)
		return
	}

	s.db.data.mu.RLock()
	var user *User
	for i := range s.db.data.Users {
		if s.db.data.Users[i].Username == req.Username {
			user = &s.db.data.Users[i]
			break
		}
	}
	s.db.data.mu.RUnlock()

	if user == nil {
		http.Error(w, "Invalid credentials", http.StatusUnauthorized)
		return
	}
	if err := bcrypt.CompareHashAndPassword([]byte(user.PasswordHash), []byte(req.Password)); err != nil {
		http.Error(w, "Invalid credentials", http.StatusUnauthorized)
		return
	}

	user.LastLogin = time.Now()
	s.db.Write()

	token := jwt.NewWithClaims(jwt.SigningMethodHS256, jwt.MapClaims{
		"id":       user.ID,
		"username": user.Username,
		"exp":      time.Now().Add(7 * 24 * time.Hour).Unix(),
	})
	tokenString, _ := token.SignedString(s.jwtSecret)

	json.NewEncoder(w).Encode(map[string]interface{}{
		"token":    tokenString,
		"username": user.Username,
		"rating":   user.Rating,
	})
}

func (s *Server) handleProfile(w http.ResponseWriter, r *http.Request) {
	userID := r.Context().Value("userID").(string)
	s.db.data.mu.RLock()
	var user *User
	for i := range s.db.data.Users {
		if s.db.data.Users[i].ID == userID {
			user = &s.db.data.Users[i]
			break
		}
	}
	s.db.data.mu.RUnlock()
	if user == nil {
		http.Error(w, "User not found", http.StatusNotFound)
		return
	}
	json.NewEncoder(w).Encode(user)
}

func (s *Server) handleLeaderboard(w http.ResponseWriter, r *http.Request) {
	limit := 10
	if l := r.URL.Query().Get("limit"); l != "" {
		if parsed, err := strconv.Atoi(l); err == nil && parsed > 0 && parsed <= 100 {
			limit = parsed
		}
	}
	s.db.data.mu.RLock()
	lb := make([]LeaderboardEntry, len(s.db.data.Leaderboard))
	copy(lb, s.db.data.Leaderboard)
	s.db.data.mu.RUnlock()

	sort.Slice(lb, func(i, j int) bool {
		return lb[i].Rating > lb[j].Rating
	})
	if len(lb) > limit {
		lb = lb[:limit]
	}
	json.NewEncoder(w).Encode(lb)
}

func (s *Server) handleRooms(w http.ResponseWriter, r *http.Request) {
	s.mu.RLock()
	var roomsList []map[string]interface{}
	for _, room := range s.rooms {
		if !room.IsPrivate && room.Status == "waiting" {
			hostName := ""
			if room.Players.White != nil {
				hostName = room.Players.White.Username
			}
			roomsList = append(roomsList, map[string]interface{}{
				"code":      room.Code,
				"host":      hostName,
				"createdAt": room.CreatedAt,
			})
		}
	}
	s.mu.RUnlock()
	json.NewEncoder(w).Encode(roomsList)
}

func (s *Server) handleValidateMove(w http.ResponseWriter, r *http.Request) {
	var req ValidateMoveRequest
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		http.Error(w, "Invalid request", http.StatusBadRequest)
		return
	}
	valid := s.engine.ValidateMove(req.Board, req.Turn, req.From, req.To)
	json.NewEncoder(w).Encode(map[string]bool{"valid": valid})
}

func (s *Server) handleShareCreate(w http.ResponseWriter, r *http.Request) {
	userID := r.Context().Value("userID").(string)
	var req struct {
		HTML string                 `json:"html"`
		Meta map[string]interface{} `json:"meta"`
	}
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		http.Error(w, "Invalid request", http.StatusBadRequest)
		return
	}
	if req.HTML == "" {
		http.Error(w, "HTML required", http.StatusBadRequest)
		return
	}

	id := generateUUID()
	website := SharedWebsite{
		ID:        id,
		HTML:      base64.StdEncoding.EncodeToString([]byte(req.HTML)),
		Meta:      req.Meta,
		OwnerID:   userID,
		Views:     0,
		CreatedAt: time.Now(),
		ExpiresAt: time.Now().Add(7 * 24 * time.Hour),
	}
	s.db.data.mu.Lock()
	s.db.data.SharedWebsites = append(s.db.data.SharedWebsites, website)
	s.db.data.mu.Unlock()
	s.db.Write()

	json.NewEncoder(w).Encode(map[string]interface{}{
		"id":  id,
		"url": "/share/" + id,
	})
}

func (s *Server) handleShareGet(w http.ResponseWriter, r *http.Request) {
	id := strings.TrimPrefix(r.URL.Path, "/share/")
	s.db.data.mu.Lock()
	var website *SharedWebsite
	for i := range s.db.data.SharedWebsites {
		if s.db.data.SharedWebsites[i].ID == id {
			website = &s.db.data.SharedWebsites[i]
			break
		}
	}
	if website != nil && website.ExpiresAt.After(time.Now()) {
		website.Views++
		s.db.data.mu.Unlock()
		s.db.Write()
		html, _ := base64.StdEncoding.DecodeString(website.HTML)
		w.Header().Set("Content-Type", "text/html")
		w.Write(html)
	} else {
		s.db.data.mu.Unlock()
		http.Error(w, "Not found", http.StatusNotFound)
	}
}

func (s *Server) handleShareDelete(w http.ResponseWriter, r *http.Request) {
	userID := r.Context().Value("userID").(string)
	id := strings.TrimPrefix(r.URL.Path, "/api/share/")
	s.db.data.mu.Lock()
	found := -1
	for i := range s.db.data.SharedWebsites {
		if s.db.data.SharedWebsites[i].ID == id && s.db.data.SharedWebsites[i].OwnerID == userID {
			found = i
			break
		}
	}
	if found >= 0 {
		s.db.data.SharedWebsites = append(s.db.data.SharedWebsites[:found], s.db.data.SharedWebsites[found+1:]...)
		s.db.data.mu.Unlock()
		s.db.Write()
		json.NewEncoder(w).Encode(map[string]bool{"ok": true})
	} else {
		s.db.data.mu.Unlock()
		http.Error(w, "Not found", http.StatusNotFound)
	}
}

func (s *Server) handleHealth(w http.ResponseWriter, r *http.Request) {
	s.mu.RLock()
	roomCount := len(s.rooms)
	connCount := len(s.users)
	s.mu.RUnlock()
	json.NewEncoder(w).Encode(map[string]interface{}{
		"status":      "ok",
		"uptime":      time.Since(startTime).Seconds(),
		"rooms":       roomCount,
		"connections": connCount,
		"ts":          time.Now().Format(time.RFC3339),
	})
}

func generateID() string {
	b := make([]byte, 16)
	rand.Read(b)
	return hex.EncodeToString(b)
}

func generateUUID() string {
	b := make([]byte, 16)
	rand.Read(b)
	return fmt.Sprintf("%x-%x-%x-%x-%x", b[0:4], b[4:6], b[6:8], b[8:10], b[10:16])
}

var startTime = time.Now()

// ==================== Middleware ====================

func authMiddleware(jwtSecret []byte, next http.HandlerFunc) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		auth := r.Header.Get("Authorization")
		if !strings.HasPrefix(auth, "Bearer ") {
			http.Error(w, "No token", http.StatusUnauthorized)
			return
		}
		token := strings.TrimPrefix(auth, "Bearer ")
		claims := &jwt.MapClaims{}
		_, err := jwt.ParseWithClaims(token, claims, func(token *jwt.Token) (interface{}, error) {
			return jwtSecret, nil
		})
		if err != nil {
			http.Error(w, "Invalid token", http.StatusUnauthorized)
			return
		}
		ctx := context.WithValue(r.Context(), "userID", (*claims)["id"])
		next(w, r.WithContext(ctx))
	}
}

// ==================== Main ====================

func main() {
	// Load environment variables
	godotenv.Load()

	jwtSecret := os.Getenv("JWT_SECRET")
	if jwtSecret == "" {
		jwtSecret = "chess_jwt_secret_CHANGE_ME"
	}
	encKey := os.Getenv("ENCRYPTION_KEY")
	if encKey == "" {
		encKey = "chess_enc_key_CHANGE_ME_32chars!!"
	}
	port := os.Getenv("PORT")
	if port == "" {
		port = "3000"
	}

	// Create encryption key
	hash := sha256.Sum256([]byte(encKey))
	encKeyBytes := hash[:]

	// Initialize database
	db := NewDB("db.json")
	if err := db.Read(); err != nil {
		log.Fatal(err)
	}

	// Create server
	server := NewServer(db, []byte(jwtSecret), encKeyBytes)

	// HTTP routes
	http.HandleFunc("/api/register", server.handleRegister)
	http.HandleFunc("/api/login", server.handleLogin)
	http.HandleFunc("/api/profile", authMiddleware([]byte(jwtSecret), server.handleProfile))
	http.HandleFunc("/api/leaderboard", server.handleLeaderboard)
	http.HandleFunc("/api/rooms", authMiddleware([]byte(jwtSecret), server.handleRooms))
	http.HandleFunc("/api/validate-move", server.handleValidateMove)
	http.HandleFunc("/api/share/create", authMiddleware([]byte(jwtSecret), server.handleShareCreate))
	http.HandleFunc("/api/share/", authMiddleware([]byte(jwtSecret), server.handleShareDelete))
	http.HandleFunc("/share/", server.handleShareGet)
	http.HandleFunc("/api/health", server.handleHealth)
	http.HandleFunc("/ws", server.handleWebSocket)

	// Serve static files
	fs := http.FileServer(http.Dir("./public"))
	http.Handle("/", fs)

	// Start server with graceful shutdown
	srv := &http.Server{Addr: ":" + port}
	go func() {
		log.Printf("Chess server running on http://localhost:%s", port)
		log.Printf("WebSocket: ws://localhost:%s/ws", port)
		if err := srv.ListenAndServe(); err != nil && err != http.ErrServerClosed {
			log.Fatal(err)
		}
	}()

	// Cleanup expired shared websites periodically
	go func() {
		ticker := time.NewTicker(1 * time.Hour)
		for range ticker.C {
			now := time.Now()
			db.data.mu.Lock()
			var valid []SharedWebsite
			for _, site := range db.data.SharedWebsites {
				if site.ExpiresAt.After(now) {
					valid = append(valid, site)
				}
			}
			if len(valid) != len(db.data.SharedWebsites) {
				db.data.SharedWebsites = valid
				db.data.mu.Unlock()
				db.Write()
			} else {
				db.data.mu.Unlock()
			}
		}
	}()

	// Graceful shutdown
	quit := make(chan os.Signal, 1)
	signal.Notify(quit, os.Interrupt)
	<-quit
	log.Println("Shutting down...")
	db.Write()
	srv.Shutdown(context.Background())
}