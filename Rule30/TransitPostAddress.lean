import Rule30.TransitPostWrite

/-!
Compile a receiver for any register depth, old bit, independent
upper input word and even delay. The sender chooses the XOR operand
in its packet. It can vary every later cell as well without changing
any higher address before or at the write.
-/
namespace Rule30.Transit.Post
open Ruler (frame)
open Arithmetic (Tape Agree)
open Ruler.Tapped.Flow (Digital)

def pad (i : Nat) (w : Tape) : Tape := fun j => if i≤j then w (j-i) else false
def phase (n i : Nat) (w : Tape) (m : Nat) := input n (pad i w) (i+(m+1))
def board (n i : Nat) (w : Tape) (m : Nat) := send n i (phase n i w m)
def stage (n i : Nat) := n+travel i

variable {n i k m : Nat} {w : Tape}

theorem phase.full (n i : Nat) (w : Tape) (m : Nat) :
    Agree (i+(m+1)) (idle n (phase n i w m)) (pad i w) :=
  decode.reads (idle.digital _) _ _

theorem phase.low (n i : Nat) (w : Tape) (m : Nat) :
    Clear i n (phase n i w m) := by
  intro j l
  exact (phase.full n i w m j (by omega)).trans (if_neg (by omega))

theorem phase.data (n i : Nat) (w : Tape) (m : Nat) (j : Nat) (le : j≤m) :
    idle n (phase n i w m) (i+j)=w j := by
  rw [phase.full n i w m _ (by omega)]
  simp [pad,show i+j-i=j by omega]

theorem address (le : 4≤n) (even : n%2=0) (i : Nat) (w : Tape) (m : Nat)
    (b : Bool) (x : Row) :
    let z := board n i w m b x
    let t := stage n i
    (∀ j, j≤m → frame z n (ray (i+j))=w j) ∧
      frame z t (ray i)=(w 0 ^^ b) ∧
      frame z t (ray i+1)=(b || side i) ∧
      (2≤travel i → frame z t (ray i+2)= !b) := by
  have low : 2≤n := by omega
  have h := phase.low n i w m
  have eq : idle n (phase n i w m) i=w 0 := phase.data n i w m 0 (by omega)
  refine ⟨fun j l => ?_,(written h low even x b).trans (by rw [eq]),
    beside h le even x b,copy h le even x b⟩
  exact (waiting (packet.ok n low (side i) b x) _ _ (Nat.le_refl _) _ (below _)).trans
    (phase.data n i w m j l)

/-- At any time and a common source, the original upper word can
be restored from the same number of raw digits including the low
ones used for addressing. -/
theorem saved (le : 2≤n) (i : Nat) (w : Tape) (m : Nat) (b : Bool) (x : Row)
    (t j : Nat) (hi : j≤m) :
    let f := bank (packet n (side i) b x) t
    convert f (idle n) (f (phase n i w m)) (i+j)=w j := by
  have h := recover (packet.ok n le (side i) b x) (pad i w) (i+(m+1)) t
  exact (h (i+j) (by omega)).trans (by simp [pad,show i+j-i=j by omega])

/-- The word before the write can also be recovered from the
unconsumed digits alone. The known cleared prefix and old bit set
the other inputs to the inverse. -/
def reference (n i : Nat) := bank (packet n (side i) false (fun _ => false)) (stage n i)

def fill (n i : Nat) (a : Bool) (observed : Tape) : Tape :=
  fun j => if j≤i then reference n i (phase n i (fun _ => a) 0) j else observed j

theorem same (n i k r : Nat) (h : Agree (i+1) (idle n k) (idle n r)) :
    Agree (i+1) (reference n i k) (reference n i r) := by
  have u := ((idle.digital n).prefix_mod _ _ _).mp h
  exact ((digital _ _).prefix_mod _ _ _).mpr u

theorem readback (le : 2≤n) (even : n%2=0) (i : Nat) (w : Tape) (m : Nat)
    (b : Bool) (x : Row) :
    let f := reference n i
    let observed := fun j => frame (board n i w m b x) (stage n i) (ray j)
    convert f (idle n) (fill n i (w 0) observed)=idle n (phase n i w m) := by
  let k := phase n i w m
  let r := phase n i (fun _ => w 0) 0
  have c : Agree (i+1) (idle n r) (idle n k) := by
    intro j lt
    rw [phase.full n i _ 0 _ (by omega),phase.full n i w m _ (by omega)]
    by_cases l : i≤j
    · simp [pad,l,show j-i=0 by omega]
    simp [pad,l]
  have e : fill n i (w 0) (fun j => frame (board n i w m b x) (stage n i) (ray j))=
      reference n i k := by
    funext j
    rw [fill]
    split
    next l => exact same n i r k c j (by omega)
    next l => exact unaffected n i k _ _ _ _ le even _ (Nat.le_refl _) _ (rays.earlier (by omega))
  dsimp only
  rw [e]
  exact convert.spec (digital _ _) (idle.digital n) k

end Rule30.Transit.Post
