import Rule30.CyclicScanEchoHeads

/-! One fixed installation per width and requested scan depth. Empty
queues are distinguished by the number of emitted zero pairs.
No count or empty date occurs in the encoder. -/
namespace Rule30.CyclicScan.Count
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open CyclicBank (move beginTape Stops)

def low (w : Input) := (w.map Prod.snd).count true
def block (p : Pair) := p.1 :: p.2 :: List.replicate 15 false
def copies (w : Input) : Nat → List Bool
  | 0 => []
  | n+1 => w.map Prod.fst ++ copies w n

def blanks (k m : Nat) := 4*m+21*(k*m)
def lead (k : Nat) (w : Input) := List.replicate (blanks k w.length) false ++ copies w w.length
def width (k m : Nat) := blanks k m+m*m+17*m
def bits (k : Nat) (w : Input) := lead k w ++ w.flatMap block
def tape (k : Nat) (v : List Bool) := bits k (encode v)
def amount (w : Input) := (w.length+1)*high w+low w

theorem copiesSize (w : Input) (n : Nat) :
    (copies w n).length=n*w.length ∧ (copies w n).count true=n*high w := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies,List.length_append,List.length_map,List.count_append,ih.1,ih.2,
      Nat.succ_mul,Nat.succ_mul]
    unfold high;omega

theorem packSize (w : Input) :
    (w.flatMap block).length=17*w.length ∧ (w.flatMap block).count true=high w+low w := by
  induction w with
  | nil => simp [high,low]
  | cons p w ih =>
    rw [List.flatMap_cons,List.length_append,List.count_append,ih.1,ih.2]
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [block,high,low,List.count_cons,List.count_replicate] <;> omega

theorem leadSize (k : Nat) (w : Input) : (lead k w).length=blanks k w.length+w.length*w.length := by
  rw [lead,List.length_append,List.length_replicate,(copiesSize w _).1]

theorem size (k : Nat) (w : Input) :
    (bits k w).length=width k w.length ∧ (bits k w).count true=amount w := by
  rw [bits,List.length_append,leadSize,(packSize w).1,List.count_append,(packSize w).2,
    lead,List.count_append,(copiesSize w _).2,amount,Nat.add_mul w.length 1,Nat.one_mul]
  simp [List.count_replicate,width];omega

theorem bound (w : Input) : low w≤w.length := by
  unfold low
  simpa using List.count_le_length (a:=true) (l:=w.map Prod.snd)

theorem threshold (w : Input) : amount w<w.length+1 ↔ high w=0 := by
  rw [amount]
  have a := bound w
  by_cases h : high w=0
  · simp [h];omega
  have u := Nat.le_mul_of_pos_right (w.length+1) (Nat.pos_of_ne_zero h)
  omega

def depth (v : List Bool) := (encode v).length+1
def located (d : List Bool → Nat) (data : List Bool → List Bool) : Encoding where
  left := Station.code.left
  right := Station.code.right
  start v := (Balance.code (d v)).start (data v)
  data v := (Balance.code (d v)).data (data v)

theorem locatedRow (d : List Bool → Nat) (data : List Bool → List Bool) (v : List Bool) :
    (located d data).row v=(Balance.code (d v)).row (data v) := rfl

def code (k : Nat) := located depth (tape k)

theorem encoded (k : Nat) (v : List Bool) :
    (code k).row v=(Balance.code (depth v)).row (tape k v) := by
  exact locatedRow depth (tape k) v

def date (k m b : Nat) := 1224+7140*width k m+1326*b

theorem first (k : Nat) (v : List Bool) (t : Nat) :
    Balance.firstAt ((code k).row v) t ↔
      Stops (beginTape v) ∧ t=date k (encode v).length (low (encode v)) := by
  rw [encoded,Balance.reading,tape,depth,Balance.arrival,(size _ _).1,(size _ _).2,
    threshold,stops,date]
  apply and_congr_right
  intro h
  simp [amount,h]

theorem correct (k : Nat) (v : List Bool) :
    Balance.detector.eventually ((code k).row v) ↔ Stops (beginTape v) := by
  rw [encoded,Balance.correct,tape,depth,(size _ _).2,threshold,stops]

end Rule30.CyclicScan.Count
