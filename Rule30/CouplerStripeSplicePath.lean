import Rule30.CouplerStripeSpliceMotion
import Rule30.CouplerStripeSplicePayload

/-! The new bit travels at maximum speed to the second branch.
Arbitrary and different eastern payloads are allowed. A disagreement
at the pin stays the first disagreement at every intervening tick. -/
namespace Rule30.WriteChain.Splice
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

private theorem following (n j : Nat) (v : Word) :
    atBit (zeros n v) (n+j)=atBit v j := by
  induction n with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add,zeros,atBit,ih]

theorem sample (m : Nat) (b : Bool) (v : Word) (j : Nat) (l : j≤steps m) :
    let x := run (seed (arm m b v)) (clock j)
    (x (2*↑j+13)=true ↔ j=steps m) ∧ x (↑(pin m)-↑(clock j))=b := by
  have g := running (arm m b v) (clock j)
  obtain ⟨a,c,_⟩ := count m b v j l
  rw [a,c,state] at g
  dsimp only
  rw [show (2:Int)*↑j+13=2*↑(5+j:Nat)+1+↑(2:Nat) by omega,
    show (↑(pin m):Int)-↑(clock j)=2*↑(5+j:Nat)+1+↑(4*(steps m-j)+2+3:Nat) by
      rw [position];unfold steps at *;unfold clock;omega,
    g.2,g.2]
  refine ⟨?_,?_⟩
  · by_cases p : j=steps m
    · rw [show steps m-j=0 by omega]
      exact ⟨fun _ => p,fun _ => rfl⟩
    rw [show steps m-j=steps m-j-1+1 by omega,(positive _ _ _).2.1]
    simp [p]
  rw [stock,following]
  rfl

theorem previous (m : Nat) (b c : Bool) (v y : Word) :
    Near (seed (arm m b v)) (seed (arm m c y)) (↑(pin m)-1) := by
  intro i l
  rw [seed,seed,split,split]
  by_cases a : i≤0
  · rw [if_pos a,if_pos a]
  rw [if_neg a,if_neg a]
  exact before _ _ _ (by unfold pin at l;omega)

theorem carried (m : Nat) {b c : Bool} (d : b≠c) (v y : Word)
    (t : Nat) (l : t≤clock (steps m)) :
    Stripe.First (run (seed (arm m b v)) t) (run (seed (arm m c y)) t) (↑(pin m)-↑t) := by
  have z := (previous m b c v y).after t
  refine ⟨fun i e => z i (by omega),?_⟩
  intro e
  have a : Near (run (seed (arm m b v)) t)
      (run (seed (arm m c y)) t) (↑(pin m)-↑t) := by
    intro i g
    rcases (show i<↑(pin m)-↑t ∨ i=↑(pin m)-↑t by omega) with p|p
    · exact z _ (by omega)
    rwa [p]
  have q := a.after (clock (steps m)-t) (↑(pin m)-↑(clock (steps m))) (by omega)
  rw [←run_add,←run_add,show t+(clock (steps m)-t)=clock (steps m) by omega,
    (sample m b v _ (Nat.le_refl _)).2,(sample m c y _ (Nat.le_refl _)).2] at q
  exact d q

end Rule30.WriteChain.Splice
