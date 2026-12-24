import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainGate

/-!
The first odd table moves west one site per tick at every depth.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def First (f : Nat → Bool) (t : Nat) := (∀s<t,f s=false) ∧ f t=true

def Common (X : Seeds) (H : Int) := ∀v a,a≤H → X false v a=X true v a

def Begin (X : Seeds) (H : Int) (t : Nat) :=
  First (score X H (fun _ => false) 0) t

variable {X : Seeds} {H : Int} {t : Nat}

theorem root {f : Nat → Bool} {s : Nat} (h : f s=true) :
    ∃t≤s, First f t := by
  classical
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases a : ∃i<s,f i=true
    · obtain ⟨i,l,u⟩ := a
      obtain ⟨j,b,c⟩ := ih i l u
      exact ⟨j,by omega,c⟩
    exact ⟨s,Nat.le_refl _,fun i l => Bool.eq_false_iff.mpr (fun z => a ⟨i,l,z⟩),h⟩

theorem target (x : Row) (H : Int) (z p : Tape) (j : Nat) :
    edit x H z p (j+1) (line H (j+1))=(x (line H (j+1)) ^^ p j) := by
  rw [edit]
  have a : line H (j+1)≠line H j-1 := by unfold line;omega
  have b := finite x H z p j (line H (j+1)) (Or.inl (by unfold line;omega))
  have h := (invert (toggle (edit x H z p j) (line H j-1) (z j)) (line H (j+1)) (p j) 0).1
  simp only [show (↑(0:Nat):Int)=0 from rfl,Int.zero_add,Rule30.run,outside _ _ _ a,b] at h
  exact h

theorem initial (g : Common X H) (p : Tape) (j : Nat) :
    score X H p (j+1) 0=false := by
  apply top_free
  intro v z
  simp only [sense,show (↑(0:Nat):Int)=0 from rfl,Int.zero_add,Rule30.run,target,
    g v _ (show line H (j+1)≤H by unfold line;omega)]

theorem advance (f g : Nat → Bool) (x : First f t) (a : g 0=false)
    (r : ∀k,g (k+1)=(g k ^^ f k)) : First g (t+1) := by
  have b (s : Nat) (l : s≤t) : g s=false := by
    induction s with
    | zero => exact a
    | succ s ih => rw [r,ih (by omega),x.1 _ (by omega)];rfl
  exact ⟨fun s u => b s (by omega),by rw [r,x.2,b _ (by omega)];rfl⟩

theorem front (g : Common X H) (e : Begin X H t) (p : Tape) (j : Nat) :
    First (score X H p j) (t+j) := by
  induction j with
  | zero => exact e
  | succ j ih => exact advance _ _ ih (initial g p j) (recurrence X H p j)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
