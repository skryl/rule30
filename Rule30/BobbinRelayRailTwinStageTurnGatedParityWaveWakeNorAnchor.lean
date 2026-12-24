import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorChoices

/-!
Absence of simultaneous highs forces the stream into equal consecutive pairs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Both halves of a complemented period begin with b low. -/
def Anchor (b : Tape) (p t : Nat) := b t=false ∧ b (t+p)=false

def Pair (a b : Tape) (t : Nat) :=
  b t=false ∧ b (t+1)=(!a t) ∧ a (t+1)=a t

variable {a b : Tape} {T p t : Nat}

theorem resetPair (h : Anti a T p) (g : Reset a b T)
    (w : Dry a b T) (u : T≤t) :
    Anchor b p t ∨ Anchor b p (t+1) := by
  rw [Anchor,Anchor,show t+1+p=t+p+1 by omega,
    g _ u,g _ (by omega),h _ u]
  have e := w t u
  have f := w (t+p) (by omega)
  rw [h _ u] at f
  cases y : a t <;> cases z : b t <;> cases r : b (t+p) <;> simp [y,z,r] at e f ⊢

theorem advance (h : Anti a T p) (g : Reset a b T)
    (w : Dry a b T) (u : T≤t) (l : Anchor b p t) :
    Pair a b t ∧ Anchor b p (t+2) := by
  have q : b (t+1)=(!a t) := by rw [g _ u,l.1,Bool.or_false]
  have z : b (t+1+p)=a t := by
    rw [show t+1+p=t+p+1 by omega,g _ (by omega),l.2,h _ u,Bool.or_false,Bool.not_not]
  have e := w (t+1) (by omega)
  have f := w (t+1+p) (by omega)
  rw [q] at e
  rw [h _ (by omega),z] at f
  have y : a (t+1)=a t := by
    cases r : a t <;> cases s : a (t+1) <;> simp [r,s] at e f ⊢
  refine ⟨⟨l.1,q,y⟩,?_,?_⟩
  · rw [show t+2=t+1+1 by omega,g _ (by omega),q,y]
    cases a t <;> rfl
  rw [show t+2+p=t+1+p+1 by omega,g _ (by omega),z,h _ (by omega),y]
  cases a t <;> rfl

theorem paired (h : Anti a T p) (g : Reset a b T)
    (w : Dry a b T) (u : T≤t) (l : Anchor b p t) (k : Nat) :
    Pair a b (t+2*k) := by
  refine (advance h g w (show T≤t+2*k by omega) ?_).1
  induction k with
  | zero => exact l
  | succ k ih =>
    rw [show t+2*(k+1)=t+2*k+2 by omega]
    exact (advance h g w (by omega) ih).2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
