import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorReset

/-!
If a simultaneous high occurs after synchronization, the literal NOR table is complete.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- All four actual input pairs occur in every p consecutive dates. -/
def Full (a b : Tape) (T p : Nat) :=
  ∀t≥T,∀x y : Bool,∃r,t≤r ∧ r<t+p ∧ a r=x ∧ b r=y

variable {a b : Tape} {T p t : Nat}

theorem three (h : Anti a T (2*p)) (g : Reset a b T) (l : T≤t) :
    (∀x : Bool,∃r,t≤r ∧ a r=x ∧ b r=false) ∧
    ∃r,t≤r ∧ a r=false ∧ b r=true := by
  constructor
  · intro x
    obtain ⟨s,u,_,w,v⟩ := both h l true x
    exact ⟨s+1,by omega,v,by rw [g _ (by omega),w];rfl⟩
  obtain ⟨s,u,_,w,v⟩ := both h l false false
  cases e : b s with
  | true => exact ⟨s,u,w,e⟩
  | false => exact ⟨s+1,by omega,v,by rw [g _ (by omega),w,e];rfl⟩

theorem live (h : Anti a T (2*p)) (g : Reset a b T)
    (w : ¬Dry a b (T+2*p+1)) : Full a b (T+2*p+1) (2*(2*p)) := by
  have l : ∃s,T+2*p+1≤s ∧ a s=true ∧ b s=true := by
    apply Classical.byContradiction
    intro r
    exact w (fun s u e => r ⟨s,u,e⟩)
  obtain ⟨s,u,q,z⟩ := l
  have k : 0<2*(2*p) := by
    by_cases e : p=0
    · subst p
      have y := h s (by omega)
      simp [q] at y
    omega
  have f : Cycle a (T+2*p+1) (2*(2*p)) := fun _ m => repeats h _ (by omega)
  have j := settled h g
  intro t v x y
  obtain ⟨d,e⟩ := three h g (show T≤t by omega)
  cases y with
  | false =>
    obtain ⟨r,o,A,B⟩ := d x
    exact bound f j k v o A B
  | true =>
    cases x with
    | false =>
      obtain ⟨r,o,A,B⟩ := e
      exact bound f j k v o A B
    | true =>
      have m : t≤s+2*(2*p)*t := by
        have : t≤2*(2*p)*t := by simpa using Nat.mul_le_mul_right t k
        omega
      exact bound f j k v m ((lookup f u t).trans q) ((lookup j u t).trans z)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
