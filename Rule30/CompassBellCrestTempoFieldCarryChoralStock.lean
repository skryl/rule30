import Rule30.CompassBellCrestTempoFieldCarryChoralGate

/-! The lower 8970 sites of the interval contain eighty-eight
complete stock periods and the standard eastbound patch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


open Rule30.HiddenTile (Strip)
open Rule30.HiddenTile.Fir (view)
open Two.Feedback.Five
open Routing.Op (LeftEq)
set_option exponentiation.threshold 12000

theorem limb : ∀i : Fin 101,
    block.testBit i.val=stock 15 (Rearm.pin 1-8970+↑i.val) := by decide +kernel

theorem stockAt (k i : Nat) (h : i<101*k) :
    (stockLine k).testBit i=stock 15 (Rearm.pin 1-8970+↑i) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [stockLine,Nat.testBit_two_pow_mul_add _ (show block<2^101 by decide)]
    split
    · exact limb ⟨i,by assumption⟩
    rw [ih _ (by omega),stock,stock]
    exact bit.same (by omega)

theorem short (k : Nat) : stockLine k<2^(101*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [stockLine,Nat.mul_succ,Nat.pow_add]
    unfold block
    omega

variable {x y : Row} {a b : Bool}

theorem base (h : Recur.Guard x (Rule30.HiddenTile.Oak.drive.make y) a) :
    Strip x (0-↑(8970:Nat)) 8970 lower := by
  intro i l
  have v := h.armed.feed.1 (Rearm.pin 1-8970+↑i)
    (by unfold Rearm.pin Rearm.stop;omega) (by omega)
  rw [view,show -Rearm.pin 1+(Rearm.pin 1-8970+↑i)=0-↑(8970:Nat)+↑i by omega] at v
  rw [v,Rearm.pad,lower,Nat.testBit_two_pow_mul_add _ (show stockLine 88<2^8888 from short 88)]
  by_cases g : i<8888
  · rw [if_pos (by unfold Rearm.pin;omega),if_pos g]
    exact (stockAt 88 i g).symm
  rw [if_neg (by unfold Rearm.pin;omega),if_neg g,
    show (Rearm.pin 1-8970+↑i-(Rearm.stop 1-17)).toNat=i-8888 by unfold Rearm.pin;omega]

theorem small : lower<2^8970 := by
  have g : stockLine 88<2^8888 := short 88
  unfold lower Rearm.patch
  omega

theorem ready (h : LeftEq x (cover b (Rule30.HiddenTile.Oak.drive.make y))) :
    Has (Recur.out x) (-8970) (prep (x 0) b) := by
  have p := primed h
  have z := p.2.2
  rw [←p.2.1] at z
  have q := guard p.1 z
  rw [p.2.1] at q
  have e : exitAt (depart x)=Recur.out x := by
    funext i
    rw [exitAt,depart,Recur.out,Rule30.HiddenTile.Fir.view_run,←run_add,view,view,view]
    congr 1;omega
  rw [e] at q
  have result := Rule30.HiddenTile.Pace.join (j:=0) (l:=8970) (base (emitted h)) q small
  rw [show (0:Int)-↑(8970:Nat)= -8970 by omega] at result
  simp only [Has,prep]
  exact ⟨result,by simp⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
