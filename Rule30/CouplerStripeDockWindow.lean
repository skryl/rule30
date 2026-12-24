import Rule30.CouplerStripeDockShield

/-! The returning launch window needs only sites −1 and above.
A count and its 4 or 8 tick branch fit inside that cone, regardless
of the older spacetime to the west. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Prepared (x : Row) (m : Nat) :=
  ∀j : Int,-1≤j → j<↑(pin m) → x j=seed (arm m false []) j

def close (x : Row) : Row := fun j => if j< -1 then stripe j else x j

theorem Prepared.payload {x : Row} {m n : Nat} (g : Prepared x m)
    (e : Splice.Ended x (↑(pin m)+1+↑n)) :
    ∃v : Word,Tail x (seed (arm m (x (pin m)) v)) (-1) := by
  have west : Near (close x) (seed (arm m false [])) (↑(pin m)-1) := by
    intro i l
    by_cases h : i< -1
    · rw [close,if_pos h,seed,if_pos (by omega)]
    rw [close,if_neg h,g i (by omega) (by omega)]
  have east : Splice.Ended (close x) (↑(pin m)+1+↑n) := by
    constructor
    · rw [close,if_neg (by omega),e.1]
    intro i l
    rw [close,if_neg (by omega),e.2 i l]
  have h : close x (pin m)=x (pin m) := by rw [close,if_neg (by omega)]
  have p := Splice.loaded west h east
  refine ⟨Splice.gather (close x) (↑(pin m)+1) n,?_⟩
  intro i l
  change x i=seed (arm m (x (pin m)) (Splice.gather (close x) (↑(pin m)+1) n)) i
  rw [←p,close,if_neg (by omega)]

theorem localRun {x y : Row} (g : Tail x y (-1)) (t : Nat) (i : Int) (l : ↑t-1≤i) :
    run x t i=run y t i := by
  have b := Stripe.rayTail g t (i-↑t) (by omega)
  rw [ray,offset,ray,offset,Int.sub_add_cancel] at b
  exact b

structure Countdown (x : Row) (m : Nat) (b : Bool) : Prop where
  actual : x (pin m)=b
  tests : ∀j≤steps m,
    let y := run x (clock j)
    (y (2*↑j+13)=true ↔ j=steps m) ∧ y (↑(pin m)-↑(clock j))=b
  motion : ∀j≤steps m,∀d≤8,
    aligned (run x (clock j+d)) (5+j) ↔
      (if j=steps m then pause b else 2)≤d

theorem Prepared.run {x : Row} {m n : Nat} (g : Prepared x m)
    (e : Splice.Ended x (↑(pin m)+1+↑n)) : Countdown x m (x (pin m)) := by
  obtain ⟨v,h⟩ := g.payload e
  refine ⟨rfl,?_,?_⟩
  · intro j l
    dsimp only
    rw [localRun h _ _ (by unfold clock;omega),
      localRun h _ (↑(pin m)-↑(clock j)) (by rw [Splice.position];unfold steps at l;unfold clock;omega)]
    exact Splice.sample _ _ _ _ l
  intro j l d u
  rw [aligned,localRun h _ _ (by unfold clock;omega),localRun h _ _ (by unfold clock;omega)]
  exact Splice.release _ _ _ _ l _

end Rule30.WriteChain.Dock
