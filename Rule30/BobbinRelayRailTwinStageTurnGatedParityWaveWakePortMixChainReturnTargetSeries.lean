import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetRelay

/-!
Every outgoing target is the next actual input on the same finite orbit segment.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def place (o : Int) (i : Nat) := o+7*↑i
def whenAt (t i : Nat) := t+27*i

def fold (b : Bool) (w : Nat → Bool) : Nat → Bool
  | 0 => b
  | i+1 => fold b w i ^^ w i

def stages (x : Row) (o d : Int) (t : Nat) (w : Nat → Bool) : Nat → Row
  | 0 => x
  | k+1 => relay (stages x o d t w k) (place o k) d (whenAt t k) (w k)

def Executed (x : Row) (o d : Int) (t : Nat) (b : Bool) (w : Nat → Bool) (k : Nat) :=
  (∀i<k,Step x (place o i) d (whenAt t i) (fold b w i) (w i)) ∧
  block x (place o k) d (whenAt t k)=home (fold b w k)

theorem pitch (o d : Int) (t i : Nat) :
    intercept (place o i) d (whenAt t i)=intercept o d t-47*↑i := by
  unfold intercept place whenAt
  omega

variable {x y : Row} {o d H : Int} {t k : Nat} {b c : Bool} {w : Nat → Bool}

theorem Keeps.weaken (a : Keeps y x H) {K : Int} (l : H≤K) : Keeps y x K :=
  fun _ g => a _ (by omega)

theorem Executed.remains (e : Executed x o d t b w k)
    (a : Keeps y x (intercept (place o k) d (whenAt t k))) :
    Executed y o d t b w k := by
  refine ⟨?_,(a.face (by omega)).trans e.2⟩
  intro i l
  apply (e.1 i l).remains
  apply a.weaken
  unfold intercept place whenAt
  omega

theorem runs (h : block x o d t=home b) (w : Nat → Bool) (k : Nat) :
    Keeps (stages x o d t w k) x (intercept o d t) ∧
      Executed (stages x o d t w k) o d t b w k := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => rfl,fun _ l => False.elim (by omega),?_⟩
    simpa only [stages,place,whenAt,fold,Nat.mul_zero,Nat.add_zero,
      Int.ofNat_zero,Int.mul_zero,Int.add_zero] using h
  | succ k ih =>
    obtain ⟨q,u⟩ := runRelay ih.2.2 (w k)
    rw [stages]
    refine ⟨ih.1.comp q (by rw [pitch];omega),?_,?_⟩
    · intro i l
      by_cases r : i=k
      · rw [r];exact u
      exact (ih.2.remains q).1 i (by omega)
    rw [fold,show place o (k+1)=place o k+7 by unfold place;omega,
      show whenAt t (k+1)=whenAt t k+27 by unfold whenAt;omega]
    exact u.next

theorem boundaries (h : block x o d t=home b) (g : block y o d t=home c)
    (a : Boundary x y (intercept o d t) t) (w : Nat → Bool) (k : Nat) :
    Boundary (stages x o d t w k) (stages y o d t w k)
      (intercept (place o k) d (whenAt t k)) (whenAt t k) := by
  induction k with
  | zero => simpa [stages,place,whenAt] using a
  | succ k ih =>
    rw [stages,stages,show place o (k+1)=place o k+7 by unfold place;omega,
      show whenAt t (k+1)=whenAt t k+27 by unfold whenAt;omega]
    exact paired (runs h w k).2.2 (runs g w k).2.2 ih (w k)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
