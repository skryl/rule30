import Rule30.QueueDialBraidMask
import Rule30.WatchHeadCanalNeedleReject

/-! The sensor samples the genuine live head. A separate one-cell
edit removes the old head parse at every address. Its discrepancy
stays at the same moving tap on all later rows. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
open Ruler (frame)
open Fast (Clock)
open Compass.Pulse (Word)

def head (n : Nat) (x y : Bool) (d : Nat) := (clock n x y).tap (index n d+1)
def edit (n : Nat) (x y : Bool) (d : Nat) : Row :=
  fun i => frame (row n x y) (tick n x y d) i ^^ decide (i=head n x y d)

variable (n : Nat) (x y : Bool) (d : Nat)

theorem changed : Rightmost (edit n x y d) (frame (row n x y) (tick n x y d)) (head n x y d) := by
  constructor
  · simp [edit]
  intro i l
  rw [edit,decide_eq_false (by omega),Bool.xor_false]

theorem west : head n x y d<1 := by
  let c := clock n x y
  have a : c.tap 1<c.tap 0 := c.decrease 0
  have b : c.tap 2<c.tap 1 := c.decrease 1
  have e : c.tap 3<c.tap 2 := c.decrease 2
  have f := c.decreasing (show 3<index n d+1 by unfold index count;omega)
  have g : c.tap 0≤4 := by unfold Clock.tap;rw [show c.d=4 from rfl];omega
  change c.tap (index n d+1)<1
  omega

theorem excluded (q : x≠y) (l : d≤1) (k : Nat) (w : Word) :
    ¬Binary.parse (clock n x y) 3 (edit n x y d) k (false::w)=true := by
  let c := clock n x y
  have a : Flare.Focus.Path.live Square.machine (tape n x y) (index n d) :=
    fun j h => before n x y _ (by unfold index at *;omega)
  have e : c.E+tick n x y d=Binary.age (index n d) (state n x y (index n d)).tape :=
    (Binary.reaches (c:=c) rfl a).2.1
  rw [terminal _ _ _ q d (by omega),show word d=false::word (d+1) by
    rcases show d=0 ∨ d=1 by omega with rfl|rfl <;> rfl] at e
  apply Binary.noHead e
  rw [Clock.row,show c.P=1 from rfl,Nat.one_mul]
  exact changed n x y d

theorem westOf {s : Nat} (l : d≤1) :
    (clock n x y).tap (rank n s)<head n x y d := by
  apply Clock.decreasing
  unfold index rank
  split <;> omega

theorem editedGate (t : Nat) (b : Bool) :
    gate b (frame (edit n x y d) t)=true ↔ x≠y ∧ y=b := by
  have h (i : Int) (l : 1≤i) : frame (edit n x y d) t i=
      frame (row n x y) (tick n x y d+t) i := by
    rw [Ruler.add]
    exact (Ruler.front (changed n x y d) t).2 i (Int.lt_of_lt_of_le (west _ _ _ _) l)
  rw [←shielding n x y b (tick n x y d+t),gate,gate,h _ (by decide),h _ (by decide),h _ (by decide)]

theorem selected (t s : Nat) (l : s≤2)
    (g : read n s (frame (edit n x y d) t)=true) :
    ∀i,(clock n x y).tap (rank n s)≤i → i≤4 →
      frame (edit n x y d) t i=frame (row n x y) (tick n x y s) i := by
  have h : x≠y ∧ fits (arm n y s) (frame (edit n x y d) t)=true := by
    simp only [read,check,Bool.or_eq_true,Bool.and_eq_true,editedGate] at g
    cases y <;> simpa using g
  rw [configured _ _ _ _ h.1 l,sampled] at h
  exact h.2

theorem misses (l : d≤1) (s : Nat) (u : d≤s) (b : s≤2) :
    read n s (frame (edit n x y d) (tick n x y s-tick n x y d))=false := by
  have e : tick n x y d≤tick n x y s := by
    by_cases v : d=s
    · rw [v];exact Nat.le_refl _
    have h : Flare.Focus.Path.live Square.machine (tape n x y) (index n s) :=
      fun j r => before n x y _ (by unfold index at *;omega)
    exact Nat.le_of_lt (Binary.earlier (loaded _ _ _) rfl h (show index n d<index n s by unfold index;omega))
  apply Bool.eq_false_iff.mpr
  intro g
  have p := selected _ _ _ _ _ _ b g _ (Int.le_of_lt (westOf _ _ _ _ l)) (by have := west n x y d;omega)
  have a := (Ruler.front (changed n x y d) (tick n x y s-tick n x y d)).1
  rw [←Ruler.add,Nat.add_sub_of_le e] at a
  exact a p

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
