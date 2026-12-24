import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorMode

/-!
The tied gate shares an operand with a second NOR whose output is fed back.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {a b c d e f j : Tape} {T t : Nat}

/-- On paired input the eighth offset is a NOR register at half rate.
The raw preceding operand f enters it as the external argument. -/
theorem companion (g : Block a b c d e f T) (v : Cells e f j T)
    (r : Pair a b t) (u : T≤t) (w : c t=true) (y : d t=e t) :
    j (t+2)=(!(f t || j t)) := by
  have h := (shift g r u w y).1
  have z : e (t+1)=(!e t) := by rw [g.2.2.1 _ u,w,y];cases e t <;> rfl
  rw [show t+2=t+1+1 by omega,v _ (by omega),h,z,v _ u]
  cases e t <;> cases f t <;> cases j t <;> rfl

/-- The tied NOR evaluates on consecutive incoming symbols. It shifts
its first operand into the resident register for the next evaluation. -/
def Twin (a d e f j : Tape) (s : Nat) :=
  ∀k,
    let r := s+2*k
    d r=e r ∧ e r=a (r-2) ∧ f r=a (r-4) ∧
    f (r+1)=((!e r) && f r) ∧ f (r+2)=e r ∧
    j (r+2)=(!(f r || j r))

theorem twins (g : Block a b c d e f T) (v : Cells e f j T)
    (u : T≤t) (r : Charged a b c t) : Twin a d e f j (t+4) := by
  intro k
  obtain ⟨A,B,C⟩ := shifted g u r k
  have y := r (k+2)
  rw [show t+2*(k+2)=t+2*k+4 by omega] at y
  have e := A.trans B.symm
  have h := shift g y.1 (by omega) y.2 e
  dsimp only
  rw [show t+4+2*k=t+2*k+4 by omega,
    show t+2*k+4-2=t+2*(k+1) by omega,show t+2*k+4-4=t+2*k by omega]
  exact ⟨e,B,C,h.1,h.2,companion g v y.1 (by omega) y.2 e⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
