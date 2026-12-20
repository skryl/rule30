import Rule30.Pulse

/-!
A growing bank of registers. At each checkpoint one more live site joins
the bank. All earlier sites read their new values simultaneously. Each
record supplies an arbitrary unary map, using two literal switches.
The proof uses a return of a finite prefix one tick AFTER each observation.
There is no inverse evolution or external input on the actual run.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank
open Pulse
set_option Elab.async false

abbrev Op := Bool × Bool
abbrev Tape := Nat → Op

/-- The reset flag and the second control bit are independently loaded.
In through mode a low second bit inverts, a high second bit passes. -/
def act (q : Op) (u : Bool) : Bool :=
  if q.1 then q.2 else u ^^ !q.2

def scan (w : Tape) (i : Nat) : Nat → Bool
  | 0 => false
  | n+1 => act (w i) (scan w (i+1) n)

/-- One five-site record. Only the first and last sites vary. -/
def card (q : Op) (j : Int) : Bool :=
  if j = 0 then q.2 else if j = 1 ∨ j = 2 then true else if j = 4 then q.1 else false

def slot : Nat → Nat
  | 0 => 0
  | n+1 => slot n + 2 * 2^(slot n + 4) + 1

def port (n : Nat) : Int := slot n
def clock (n : Nat) := 2^(slot n + 4) - 1

theorem separation (n : Nat) : port n + 5 ≤ port (n+1) ∧
    port n + 2*(clock n : Int) < port (n+1) := by
  have d : slot n+4 < 2^(slot n+4) := Nat.lt_two_pow_self
  unfold port clock
  rw [slot]
  omega

theorem before {i j : Nat} (h : i ≤ j) : port i ≤ port j := by
  induction h with
  | refl => exact Int.le_refl _
  | @step m _ ih => change port i ≤ port (m+1); have := (separation m).1; omega

theorem bound (n : Nat) : (n:Int) ≤ port n := by
  induction n with
  | zero => decide
  | succ n ih => have := (separation n).1; omega

theorem next (n : Nat) : clock n < clock (n+1) := by
  have h := (separation n).1
  unfold port at h
  have d := Nat.pow_le_pow_right (by decide : 0 < 2) (show slot n+4+1 ≤ slot (n+1)+4 by omega)
  rw [Nat.pow_succ] at d
  have : 0 < 2^(slot n+4) := Nat.two_pow_pos _
  unfold clock
  omega

/-- A finite prefix, between blank backgrounds in the same phase for
all operands, programs and lengths. -/
def program (w : Tape) : Nat → Row
  | 0 => fun _ => false
  | n+1 => fun j => if port n ≤ j then card (w n) (j-port n) else program w n j

/-- The countably infinite version has a sparse, generally nonperiodic
right half-line. Each finite run below uses the simpler program above. -/
def feed (w : Tape) : Row := fun j => program w (j.toNat+1) j

theorem same (w : Tape) {n N : Nat} (le : n ≤ N) (j : Int) (h : j < port n) :
    program w N j = program w n j := by
  induction le with
  | refl => rfl
  | @step m l ih => simp only [program,if_neg (show ¬ port m ≤ j by have := before l; omega),ih]

theorem take (w : Tape) (n : Nat) (j : Int) (h : j < port n) :
    feed w j = program w n j := by
  unfold feed
  rcases Nat.le_total n (j.toNat+1) with l|l
  · exact same _ l _ h
  exact (same _ l _ (by have := bound (j.toNat+1); omega)).symm

theorem blankLeft (w : Tape) (n : Nat) (j : Int) (h : j < 0) :
    program w n j = false := same w (Nat.zero_le n) j h

theorem blankRight (w : Tape) (n : Nat) : Blank (program w (n+1)) (port n + 4) := by
  intro j hj
  simp only [program,if_pos (show port n ≤ j by omega)]
  rw [card,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem placed (w : Tape) {i N : Nat} (le : i < N) (j : Int)
    (lo : port i ≤ j) (hi : j < port (i+1)) :
    program w N j = card (w i) (j-port i) := by
  rw [same w le j hi]
  simp only [program,if_pos lo]

theorem literal (w : Tape) {i N : Nat} (le : i < N) :
    program w N (port i) = (w i).2 ∧ program w N (port i+4) = (w i).1 := by
  have := (separation i).1
  rw [placed w le _ (by omega) (by omega),placed w le (port i+4) (by omega) (by omega),
    Int.sub_self,show port i+4-port i=4 by omega]
  simp [card]

/-- One step in the eastbound frame takes y to x. -/
def Pre (x y : Row) := ∀ j : Int, 0 ≤ j → y j = (x j ^^ (y (j+1) || y (j+2)))

/-- Both components that can influence the two lower sites. -/
def Carry (y : Row) (j : Int) (a : Bool) :=
  y j = a ∧ (y j || y (j+1)) = a

theorem prior (w : Tape) (n : Nat) :
    Pre (program w (n+1)) (cell (program w (n+1)) (clock n)) := by
  intro j hj
  have r := periodic (L:=slot n+4)
    (show Blank (program w (n+1)) (↑(slot n+4:Nat)) by
      simpa [port] using blankRight w n) 0 0 j (by omega)
  have d : clock n+1 = delay (slot n+4) 0 := by
    unfold clock delay
    rw [Nat.add_zero,Nat.sub_add_cancel (Nat.two_pow_pos _)]
  rw [Nat.zero_add,← d,tick,start] at r
  rw [←r,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem pass {x y : Row} (inv : Pre x y) {i j : Int} {a : Bool}
    (lo : 0 ≤ i) (le : i ≤ j) (empty : ∀ k, i ≤ k → k < j → x k = false)
    (high : Carry y j a) : Carry y i a := by
  suffices h : ∀ d : Nat, i + d ≤ j → Carry y (j-d) a by
    simpa only [show j-↑(j-i).toNat=i by omega] using h (j-i).toNat (by omega)
  intro d
  induction d with
  | zero => intro _; simpa using high
  | succ d ih =>
    intro hd
    obtain ⟨h,e⟩ := ih (by omega)
    have p : y (j-↑(d+1:Nat)) = a := by
      rw [inv _ (by omega),empty _ (by omega) (by omega),
        show j-↑(d+1:Nat)+1=j-d by omega,show j-↑(d+1:Nat)+2=j-d+1 by omega,e]
      simp
    exact ⟨p, by rw [p,show j-↑(d+1:Nat)+1=j-d by omega,h];simp⟩

private theorem table (q : Op) (a u v : Bool) (hu : u = a) (hv : (u || v) = a) :
    let b4 := q.1 ^^ (u || v)
    let b3 := false ^^ (b4 || u)
    let b2 := true ^^ (b3 || b4)
    let b1 := true ^^ (b2 || b3)
    let b0 := q.2 ^^ (b1 || b2)
    b0 = act q a ∧ (b0 || b1) = act q a := by
  rcases q with ⟨x,y⟩
  decide +revert +kernel

theorem through {x y : Row} (inv : Pre x y) {j : Int} {a : Bool} {q : Op}
    (lo : 0 ≤ j) (packet : ∀ k, j ≤ k → k < j+5 → x k = card q (k-j))
    (high : Carry y (j+5) a) : Carry y j (act q a) := by
  have step (i : Int) (l : j ≤ i) (r : i < j+5) :
      y i = (card q (i-j) ^^ (y (i+1) || y (i+2))) := by
    rw [inv _ (by omega),packet i l r]
  have e0 := step j (by omega) (by omega)
  have e1 := step (j+1) (by omega) (by omega)
  have e2 := step (j+2) (by omega) (by omega)
  have e3 := step (j+3) (by omega) (by omega)
  have e4 := step (j+4) (by omega) (by omega)
  simp only [Int.sub_self,show ∀ k : Int, j+k-j=k by omega,Int.add_assoc,Int.reduceAdd] at e0 e1 e2 e3 e4
  apply show (y j = act q a ∧ (y j || y (j+1)) = act q a) → Carry y j (act q a) from id
  rw [e0,e1,e2,e3,e4]
  simpa only [Int.add_assoc,Int.reduceAdd] using table q a _ _ high.1 high.2

end Rule30.ForwardLoom.Bobbin.Relay.Bank
