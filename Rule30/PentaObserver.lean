import Rule30.PentaBinary
import Rule30.TrackOriginLiteral
import Rule30.DoubleRelayBobbinTrackRetrySignal

/-! Read a literal tape and program on one orbit. The two natural-number
registers and all sample choices are external. The reader keeps sampling
after the first empty tape, without knowing its date in advance. -/
namespace Rule30.Penta.Observer
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin.Track
open ForwardLoom.Spur
open TrackOrigin (board literal)
set_option Elab.async false

abbrev Hands := Walker.Hands

def row (p : CTS.Program) (w : Word) := (literal p).row w

/-- A sample on a ray, measured in panel periods from the current opening. -/
def visit (q : Panel) (x : Row) (s : Hands) (d r : Nat) :=
  Ruler.frame x (q.P*s.elapsed+1+q.P*d) (q.tap r)

def high (q : Panel) (x : Row) (s : Hands) (n : Nat) :=
  visit q x s (skip (3*n) false) (3*n+1)

def empty (q : Panel) (x : Row) (s : Hands) (n k : Nat) :=
  visit q x s (Retry.alarmDelay q (3*n) k) (3*n+2)

/-- Advance a virtual empty symbol by a complete rank, retaining
alignment even beyond termination. No raw orbit cells are edited. -/
def advance (p : CTS.Program) (n : Nat) (s : Hands) (b e : Bool) : Hands :=
  if e then ⟨s.elapsed+2^(3*n)*7,s.extent+3⟩ else Walker.advance p n s b

/-- The row embeds the header of c. The reader uses table p.
Usually c=p. A fixed unused header c is also allowed when the
entire table is supplied to the external reader. -/
def hands (c p : CTS.Program) (w : Word) (x : Row) : Nat → Hands
  | 0 => ⟨launch 0 w,limit 0 w⟩
  | n+1 =>
    let s := hands c p w x n
    let q := board c w
    advance p n s (high q x s n) (empty q x s n 0)

def clock (c p : CTS.Program) (w : Word) (n : Nat) := hands c p w (row c w) n
def opened (c p : CTS.Program) (w : Word) (n : Nat) :=
  (board c w).P*(clock c p w n).elapsed+1

variable {p : CTS.Program} {w : Word} {n k : Nat} {s : Hands}

def Ready (p : CTS.Program) (w : Word) (n : Nat) (s : Hands) :=
  s.elapsed=launch (3*n) (line p w n) ∧ s.extent=limit (3*n) (line p w n)

theorem arrived (c : CTS.Program) (h : Ready p w n s) :
    Ruler.frame (row c w) ((board c w).P*s.elapsed+1)=
      (board c w).deck (3*n) (line p w n) := by
  rw [h.1,row,TrackOrigin.literalRow,Panel.deck,(board c w).fromSeed]
  rfl

theorem head (c : CTS.Program) (h : Ready p w n s) :
    high (board c w) (row c w) s n=true ↔ (line p w n).head?=some true := by
  rw [high,visit,Ruler.add,arrived c h]
  have z := Lamp.head (board c w) (3*n) (line p w n)
  rw [←(board c w).clock] at z
  exact z

theorem vacant (c : CTS.Program) (h : Ready p w n s) (k : Nat) :
    empty (board c w) (row c w) s n k=true ↔ line p w n=[] := by
  rw [empty,visit,Ruler.add,arrived c h]
  exact Retry.alarm_later ..

theorem ready (c p : CTS.Program) (w : Word) (n : Nat) : Ready p w n (clock c p w n) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [clock,hands]
    change Ready p w (n+1) (advance p n (clock c p w n)
      (high (board c w) (row c w) (clock c p w n) n)
      (empty (board c w) (row c w) (clock c p w n) n 0))
    cases g : line p w n with
    | nil =>
      rw [advance,if_pos ((vacant c ih 0).mpr g),Ready,HiddenTile.Ivy.Fifo.tick,g]
      have a : launch (3*n) []+2^(3*n)*7=launch (3*n+3) [] := Retry.crossed (3*n) []
      dsimp only
      rw [ih.1,ih.2,g,Nat.mul_succ]
      exact ⟨a,rfl⟩
    | cons b u =>
      have e : high (board c w) (row c w) (clock c p w n) n=b := by
        apply Bool.eq_iff_iff.mpr
        rw [head c ih,g];simp
      have f : empty (board c w) (row c w) (clock c p w n) n 0≠true :=
        mt (vacant c ih 0).mp (by rw [g];simp)
      rw [advance,if_neg f,e,Ready,Walker.symbols p w n b u g,Walker.advance]
      dsimp only
      rw [ih.1,ih.2,g,Nat.mul_succ,consLimit]
      refine ⟨(crossed p (3*n) b u).2,?_⟩
      rw [limit,limit,List.length_append]
      omega

def date (c p : CTS.Program) (w : Word) (n k : Nat) :=
  opened c p w n+(board c w).P*Retry.alarmDelay (board c w) (3*n) k

def site (c p : CTS.Program) (w : Word) (n k : Nat) :=
  (board c w).tap (3*n+2)+(date c p w n k:Int)

def alarm (c p : CTS.Program) (w : Word) (n k : Nat) :=
  run (row c w) (date c p w n k) (site c p w n k)

def headDate (c p : CTS.Program) (w : Word) (n : Nat) :=
  opened c p w n+(board c w).P*skip (3*n) false

def headSite (c p : CTS.Program) (w : Word) (n : Nat) :=
  (board c w).tap (3*n+1)+(headDate c p w n:Int)

def bit (c p : CTS.Program) (w : Word) (n : Nat) :=
  run (row c w) (headDate c p w n) (headSite c p w n)

theorem actual (c p : CTS.Program) (w : Word) (n k : Nat) :
    alarm c p w n k=true ↔ line p w n=[] :=
  vacant c (ready c p w n) k

theorem actualHead (c p : CTS.Program) (w : Word) (n : Nat) :
    bit c p w n=true ↔ (line p w n).head?=some true :=
  head c (ready c p w n)

theorem timestamp (c p : CTS.Program) (w : Word) (n : Nat) :
    Ruler.frame (row c w) (opened c p w n)=(board c w).deck (3*n) (line p w n) :=
  arrived c (ready c p w n)

theorem late (c p : CTS.Program) (w : Word) (n k : Nat) :
    opened c p w n+k<date c p w n k :=
  Nat.add_lt_add_left (Retry.alarm_long ..) _

theorem later (c p : CTS.Program) (w : Word) (n : Nat) : opened c p w n<opened c p w (n+1) := by
  rw [opened,opened,(ready ..).1,(ready ..).1,Nat.mul_succ]
  have f := Retry.interval (3*n) (line p w n) p
  rw [←show line p w (n+1)=Retry.nextTape p (3*n) (line p w n) from Retry.tape_next p w n] at f
  rw [show launch (3*n+3) (line p w (n+1))=_ from f.symm]
  exact Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right
    (Retry.duration_pos ..)) ((board c w).e.positive _))

/-- For the zero-retry appointments, both sensor bits are available
before either query for the following command. -/
theorem order (c p : CTS.Program) (w : Word) (n : Nat) :
    date c p w n 0≤headDate c p w n ∧ headDate c p w n<date c p w (n+1) 0 := by
  have e : skip (3*n) false=2^(3*n)*3 := by rw [skip,Nat.pow_succ];simp;omega
  have a (j : Nat) : Retry.alarmDelay (board c w) j 0=Retry.delay (board c w) j := by
    simp [Retry.alarmDelay]
  rw [date,date,headDate,a,a,e]
  refine ⟨Nat.add_le_add_left (Nat.mul_le_mul_left _ (Retry.delay_le ..)) _,?_⟩
  apply Nat.add_lt_add_of_lt_of_le (later ..)
  apply Nat.mul_le_mul_left
  rw [Retry.delay,Nat.mul_succ 3 n,Nat.pow_add,show (2:Nat)^3=8 by decide,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  split <;> decide

/-- A prefix of the row itself supplies the initial input. -/
def initial (x : Row) (m : Nat) := List.ofFn fun i : Fin m => x (↑i.val+2)

theorem recover (p : CTS.Program) (w : Word) : initial (row p w) w.length=w := by
  apply List.ext_getElem
  · simp [initial]
  intro i _ hi
  simp only [initial,List.getElem_ofFn,row,TrackOrigin.literalRow]
  have h := TrackOrigin.tagBit p w (i+1) (by simp [TrackOrigin.tag];omega)
  simp only [TrackOrigin.tag,List.getElem_cons_succ,List.getElem_append_left hi,
    Int.natCast_succ,Int.add_assoc] at h
  exact h

end Rule30.Penta.Observer
