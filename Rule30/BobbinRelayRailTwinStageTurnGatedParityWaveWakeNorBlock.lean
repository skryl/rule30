import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorAnchor

/-!
Two ordinary ticks copy a paired operand and shift its predecessor to the tied-input gate.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Rule 30 in adjacent westbound lanes. -/
def Cells (a b c : Tape) (T : Nat) :=
  ∀t≥T,c (t+1)=(a t ^^ (b t || c t))

def Block (a b c d e f : Tape) (T : Nat) :=
  Cells a b c T ∧ Cells b c d T ∧ Cells c d e T ∧ Cells d e f T

variable {a b c d e f : Tape} {T t : Nat}

theorem charging (g : Cells a b c T) (r : Pair a b t) (u : T≤t) :
    c (t+2)=((!a t) || c t) := by
  rw [show t+2=t+1+1 by omega,g _ (by omega),g _ u,r.1,r.2.1,r.2.2]
  cases a t <;> cases c t <;> rfl

theorem push (g : Block a b c d e f T) (r : Pair a b t)
    (u : T≤t) (w : c t=true) :
    c (t+2)=true ∧ d (t+2)=a t ∧ e (t+2)=a t := by
  rcases g with ⟨j,k,l,_⟩
  have x : c (t+1)=(!a t) := by
    rw [j _ u,w,Bool.or_true,Bool.xor_true]
  have y : d (t+1)=true := by rw [k _ u,w,r.1];rfl
  refine ⟨by rw [charging j r u,w,Bool.or_true],?_,?_⟩
  · rw [show t+2=t+1+1 by omega,k _ (by omega),x,y,r.2.1]
    cases a t <;> rfl
  rw [show t+2=t+1+1 by omega,l _ (by omega),x,y]
  cases a t <;> rfl

theorem shift (g : Block a b c d e f T) (r : Pair a b t)
    (u : T≤t) (w : c t=true) (y : d t=e t) :
    f (t+1)=((!e t) && f t) ∧ f (t+2)=e t := by
  rcases g with ⟨_,k,l,m⟩
  have i : d (t+1)=true := by rw [k _ u,w,r.1];rfl
  have j : e (t+1)=(!e t) := by rw [l _ u,w,y];cases e t <;> rfl
  have a : f (t+1)=((!e t) && f t) := by
    rw [m _ u,y];cases e t <;> cases f t <;> rfl
  refine ⟨a,?_⟩
  rw [show t+2=t+1+1 by omega,m _ (by omega),a,i,j]
  cases e t <;> cases f t <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
