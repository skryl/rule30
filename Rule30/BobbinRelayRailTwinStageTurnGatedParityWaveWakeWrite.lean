import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeRegister

/-!
A periodic comparison between two visits changes from equal targets to distinct targets at least once every two delays.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A change from coincident to distinct targets. -/
theorem rise {f : Nat → Bool} {t u : Nat} (h : t≤u)
    (a : f t=false) (b : f u=true) :
    ∃r,t≤r ∧ r<u ∧ f r=false ∧ f (r+1)=true := by
  induction h with
  | refl => rw [a] at b;contradiction
  | @step u l ih =>
    cases z : f u with
    | false => exact ⟨u,l,Nat.lt_succ_self _,z,b⟩
    | true =>
      obtain ⟨s,v,w,d⟩ := ih z
      exact ⟨s,v,by omega,d⟩

theorem edge {f : Nat → Bool} {p t : Nat}
    (a : ∀s≥t,f (s+p)=(!f s)) :
    ∃r,t≤r ∧ r<t+2*p ∧ f r=false ∧ f (r+1)=true := by
  obtain ⟨s,u,v,y⟩ : ∃s,t≤s ∧ s≤t+p ∧ f s=false := by
    cases e : f t with
    | false => exact ⟨t,Nat.le_refl _,by omega,e⟩
    | true => exact ⟨t+p,by omega,Nat.le_refl _,by rw [a _ (Nat.le_refl _),e]; rfl⟩
  have b : f (s+p)=true := by rw [a s u,y];rfl
  obtain ⟨r,h,k,w⟩ := rise (Nat.le_add_right _ _) y b
  exact ⟨r,by omega,by omega,w⟩

variable {x : Row} {o d : Int} {p t T : Nat}

theorem separation (a : Toggle x o d T (2*p)) (h : T≤t) :
    ∃r,t≤r ∧ r<t+2*p ∧
      rail x o r d=rail x o (r+p) d ∧
      rail x o (r+1) d≠rail x o (r+p+1) d := by
  have z (s : Nat) (l : t≤s) :
      changed x o p (s+p) d=(!changed x o p s d) := by
    rw [changed,changed,show s+p+p=s+2*p by omega,(a s (by omega)).1]
    cases rail x o s d <;> cases rail x o (s+p) d <;> rfl
  obtain ⟨r,u,v,b,c⟩ := edge (f:=fun s => changed x o p s d) z
  refine ⟨r,u,v,?_,?_⟩
  · exact Eq.symm (by simpa [changed] using b)
  rw [changed,show r+1+p=r+p+1 by omega] at c
  exact Ne.symm (bne_iff_ne.mp c)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
