import Rule30.ClockSelectorCompare
import Rule30.ClockSelectorBackground

/-!
A finite input between two fixed backgrounds. The upstream pin is a
single original cell. Neither the stored phase, the gate sequence
nor the periodic background is adjusted after that cell is chosen.
-/
namespace Rule30.ClockSelector
open Ruler (frame)
open Background (Tail sky)
open Quad.Glider.Courier (rewind rewind_low Below)
open ForwardLoom
open ForwardLoom.Weave (Script width score)

theorem prepare_tail {x y : Row} {j : Int} {p t m n : Nat} (hj : 0≤j)
    (h : Tail y (p+t) n) : Tail (prepare x y j m t) p (n+t) := by
  have z : Tail (frame (rewind (checker j m) y j t) t) (p+t) n := by
    intro i hi
    rw [rewind_low _ _ _ _ i (by omega)]
    exact h i hi
  have f := Background.prior z
  intro i hi
  rw [prepare, Quad.Glider.Courier.paste,if_pos (by omega)]
  exact f i hi

abbrev Code := List (Forward.Gate × Bool)

def address (w : Script) (k : Nat) : Int := 398+↑(width (blocks w k))+957
def pin (w : Script) (k : Nat) (v : Bool) : Row := fun i =>
  if i=address w k then v else false

def encode (w : Script) (k : Nat) (v : Bool) (g : Code) :=
  run (pin w k v) 398 w k (Forward.finite g)

theorem east (w : Script) (k : Nat) (v : Bool) (g : Code) (i : Int)
    (hi : address w k ≤ i) : encode w k v g i = pin w k v i := by
  unfold address at hi
  unfold encode run splice
  rw [above _ _ _ _ _ i (by omega), source, lay, if_pos (by omega),
    Weave.upper _ _ _ hi]

theorem west (w : Script) (k : Nat) (v : Bool) (g : Code) :
    Tail (encode w k v g) 0 (g.length+7+(date w k+306)) := by
  unfold encode run splice lower
  apply prepare_tail (by decide)
  apply prepare_tail (by decide)
  intro i hi
  have f := (Forward.fixed_tails g false).1 i hi
  have e : i - (398-392-6) = i := by omega
  rw [continueWith,e,f,sky]
  have h : (0+(date w k+306)+7)%12=0 := by have := reset w k; omega
  rw [Background.tile,h,show 455-(-i-1).toNat%456=(i%456).toNat by omega]
  rfl

theorem single (w : Script) (k : Nat) (g : Code) (i : Int) :
    encode w k false g i ≠ encode w k true g i ↔ i=address w k := by
  by_cases e : i = address w k
  · subst i
    rw [east _ _ _ _ _ (by omega),east _ _ _ _ _ (by omega)]
    simp [pin]
  have same : encode w k false g i = encode w k true g i := by
    by_cases hi : address w k ≤ i
    · rw [east _ _ _ _ _ hi,east _ _ _ _ _ hi]
      simp [pin,e]
    by_cases lo : i<398-392
    · exact common _ _ _ _ _ _ i lo
    unfold encode run splice
    rw [above _ _ _ _ _ i (by omega), above _ _ _ _ _ i (by omega)]
    by_cases h : i<398
    · simp only [source,lay,if_neg (show ¬398≤i by omega),if_pos (show 398-392≤i by omega)]
    rw [source,source,lay,lay,if_pos (by omega),if_pos (by omega)]
    exact Weave.separate _ _ _ _ (by unfold address at hi;omega)
  simp [same,e]

theorem execute (w : Script) (k : Nat) (v : Bool) (g : Code)
    (lower : k≤score w v) (i : Nat) :
    frame (encode w k v g) (date w k+313+312*i) (-456*↑i) =
      Forward.eval (Forward.finite g) (decide (score w v=k)) i := by
  have on : pin w k v (398+↑(width (blocks w k))+957)=v := by simp [pin,address]
  simpa only [show (398:Int)-398=0 by decide,Int.zero_sub,Int.neg_mul] using
    launch on lower (Forward.finite g) i

end Rule30.ClockSelector
