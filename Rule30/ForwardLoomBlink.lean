import Rule30.ForwardLoomLensCode

/-! At a legal launch, the ray two places below the literal head
changes on the next ordinary tick exactly when the head is high.
The direction of a high transition can be programmed per command. -/
namespace Rule30.ForwardLoom.Blink
open Glass
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)

structure Plan where
  side : Bool
  value : Nat → Bool

theorem reset (x : Row) (p : Int) (t : Nat) (b : Bool) (u : Nat) :
    let y := Glass.set x p t b
    Glass.set x p u (frame y u p)=y := by
  let y := Glass.set x p t b
  let z := Glass.set x p u (frame y u p)
  change z=y
  have g : ∀i>p,z i=y i :=
    fun i h => (above _ _ _ _ _ h).trans (above _ _ _ _ _ h).symm
  funext i
  rcases Int.lt_trichotomy i p with h|h|h
  · unfold z y
    rw [Glass.set,if_pos h,Glass.set,if_pos h]
  · subst i
    apply Classical.byContradiction
    intro e
    have a : Rightmost z y p := ⟨e,g⟩
    exact (Ruler.front a u).1 (fixed _ _ _ _)
  exact g i h

variable (p : Plan) (c : Clock) (i : Nat)

def latch := Glass.set (turn c i) (slot c i-1) (ticks c i false) false
def place := Glass.set (latch c i) (slot c i-2) (ticks c i p.side) (p.value i)

def pick (b : Bool) : Bool :=
  if b then frame (latch c i) (ticks c i true) (slot c i-1)
  else frame (place p c i) (ticks c i false) (slot c i-2)

theorem rewrite {f : Glass.Rule} (e : f i=pick p c i) :
    Glass.prepared f c i=place p c i := by
  have a : first f c i=latch c i := by
    rw [first,e]
    exact reset _ _ _ _ _
  rw [prepared,a,e]
  exact reset _ _ _ _ _

structure Entry (p : Plan) (i : Nat) (b : Bool) (x : Row) (r : Int) : Prop where
  head : x r=b
  guard : b=false → x (r-1)=false
  driven : b=p.side → x (r-2)=p.value i

theorem produces {f : Glass.Rule} (e : f i=pick p c i) (b : Bool) :
    Entry p i b (frame (Glass.prepared f c i) (ticks c i b)) (slot c i) := by
  constructor
  · cases b
    · exact zeroHead ..
    exact one ..
  · rintro rfl
    rw [rewrite p c i e,place,higher _ _ _ _ _ _ (by omega),latch,fixed]
  rintro rfl
  rw [rewrite p c i e,place,fixed]

theorem Entry.transfer {p : Plan} {i : Nat} {b : Bool} {x y : Row} {r s : Int}
    (h : Entry p i b x r) (g : ∀d : Int, 0≤d → d≤2 → y (s-d)=x (r-d)) :
    Entry p i b y s := by
  have a := g 0 (by omega) (by omega)
  simp only [Int.sub_zero] at a
  exact ⟨a.trans h.head,fun e => (g 1 (by omega) (by omega)).trans (h.guard e),
    fun e => (g 2 (by omega) (by omega)).trans (h.driven e)⟩

end Rule30.ForwardLoom.Blink
