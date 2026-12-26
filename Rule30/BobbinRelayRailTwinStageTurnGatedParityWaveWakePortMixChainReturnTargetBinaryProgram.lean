import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetBinaryOp

/-!
Arbitrary finite binary instructions. Every stage receives the preceding result on the same row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

abbrev Script := Nat → Command

def dateAt (t i : Nat) := t+20*i

def fold (b : Bool) (w : Script) : Nat → Bool
  | 0 => b
  | i+1 => (w i).fn (fold b w i) (w i).arg

def stages (x : Row) (o d : Int) (t : Nat) (w : Script) : Nat → Row
  | 0 => x
  | k+1 => relay (stages x o d t w k) (place o k) d (dateAt t k) (w k)

def Executed (x : Row) (o d : Int) (t : Nat) (b : Bool) (w : Script) (k : Nat) :=
  (∀i<k,Step x (place o i) d (dateAt t i) (fold b w i) (w i)) ∧
  block x (place o k) d (dateAt t k)=home (fold b w k)

theorem pitch (o d : Int) (t i : Nat) :
    intercept (place o i) d (dateAt t i)=intercept o d t-33*↑i := by
  unfold intercept place dateAt
  omega

variable {x y : Row} {o d : Int} {t k : Nat} {b c : Bool} {w : Script}

theorem Executed.remains (e : Executed x o d t b w k)
    (a : Keeps y x (intercept (place o k) d (dateAt t k))) :
    Executed y o d t b w k := by
  refine ⟨?_,(a.face (by omega)).trans e.2⟩
  intro i l
  apply (e.1 i l).remains
  apply a.weaken
  unfold intercept place dateAt
  omega

theorem runs (h : block x o d t=home b) (w : Script) (k : Nat) :
    Keeps (stages x o d t w k) x (intercept o d t) ∧
      Executed (stages x o d t w k) o d t b w k := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => rfl,fun _ l => False.elim (by omega),?_⟩
    simpa only [stages,place,dateAt,fold,Nat.mul_zero,Nat.add_zero,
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
      show dateAt t (k+1)=dateAt t k+20 by unfold dateAt;omega]
    exact u.next

theorem shared (h : block x o d t=home b) (g : block y o d t=home c)
    (a : Boundary x y (intercept o d t) t) (p : ∀i<intercept o d t,x i=y i)
    (w : Script) (k : Nat) :
    Boundary (stages x o d t w k) (stages y o d t w k)
      (intercept (place o k) d (dateAt t k)) (dateAt t k) ∧
      ∀i<intercept o d t,stages x o d t w k i=stages y o d t w k i := by
  induction k with
  | zero => simpa [stages,place,dateAt] using And.intro a p
  | succ k ih =>
    rw [stages,stages,show place o (k+1)=place o k+7 by unfold place;omega,
      show dateAt t (k+1)=dateAt t k+20 by unfold dateAt;omega]
    exact ⟨paired (runs h w k).2.2 (runs g w k).2.2 ih.1 (w k),
      joinWest (covered ih.1 (loadFeed (w k).arg) 10) (issueWest ih.1 ih.2 _ _) _⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
