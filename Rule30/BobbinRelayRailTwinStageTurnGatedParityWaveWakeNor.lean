import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireBusTrain

/-!
A stream inverted after an even shift realizes every consecutive pair.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A binary stream complemented after p ticks. -/
def Anti (a : Tape) (T p : Nat) := ∀t≥T,a (t+p)=(!a t)

def Cycle (a : Tape) (T p : Nat) := ∀t≥T,a (t+p)=a t

variable {a : Tape} {T p t : Nat}

theorem repeats (h : Anti a T p) : Cycle a T (2*p) := by
  intro t l
  rw [Nat.two_mul,←Nat.add_assoc,h _ (by omega),h _ l,Bool.not_not]

theorem shape (h : Anti a T (2*p)) (l : T≤t) (c : Bool) :
    ∃s,t≤s ∧ s<t+2*p ∧ (a s ^^ a (s+1))=c := by
  apply Classical.byContradiction
  intro e
  have w (s : Nat) (u : t≤s) (v : s<t+2*p) : a (s+1)=(a s ^^ (!c)) := by
    have g : (a s ^^ a (s+1))≠c := fun y => e ⟨s,u,v,y⟩
    cases m : a s <;> cases n : a (s+1) <;> cases c <;> simp [m,n] at g ⊢
  have y (i : Nat) (v : i≤p) : a (t+2*i)=a t := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show t+2*(i+1)=t+2*i+1+1 by omega,w _ (by omega) (by omega),
        w _ (by omega) (by omega),ih (by omega)]
      cases a t <;> cases c <;> rfl
  have g := y p (Nat.le_refl _)
  rw [h t l] at g
  cases u : a t <;> simp [u] at g

theorem both (h : Anti a T (2*p)) (l : T≤t) (x y : Bool) :
    ∃s,t≤s ∧ s<t+2*(2*p) ∧ a s=x ∧ a (s+1)=y := by
  obtain ⟨s,u,v,g⟩ := shape h l (x ^^ y)
  by_cases e : a s=x
  · rw [e,Bool.xor_right_inj] at g
    exact ⟨s,u,by omega,e,g⟩
  refine ⟨s+2*p,by omega,by omega,?_⟩
  rw [h _ (by omega),show s+2*p+1=s+1+2*p by omega,h _ (by omega)]
  cases m : a s <;> cases n : a (s+1) <;> cases x <;> cases y <;>
    simp [m,n] at g e ⊢

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
