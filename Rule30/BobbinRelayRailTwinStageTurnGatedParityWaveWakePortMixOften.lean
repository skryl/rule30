import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixUnequal

/-!
One fixed output coordinate exhibits nonlinear dependence arbitrarily late.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Often (P : Nat → Prop) := ∀s,∃t,s≤t ∧ P t

def Mixed (g : Bool → Bool → Bool) :=
  (g false false ^^ g false true)≠(g true false ^^ g true true)

def Seen (X : Four) (f : Arm → Tape) := Often (fun t => Mixed (fun u v => f (X u v) t))

theorem avoid {P : Nat → Prop} (h : ¬Often P) : ∃s,∀t≥s,¬P t := by
  apply Classical.byContradiction
  intro e
  apply h
  intro s
  apply Classical.byContradiction
  intro w
  exact e ⟨s,fun t u v => w ⟨t,u,v⟩⟩

theorem constant {X : Four} {f : Arm → Tape} (h : ¬Seen X f) : ∃s,Linear X f s := by
  obtain ⟨s,w⟩ := avoid h
  exact ⟨s,fun t u => Classical.byContradiction (w t u)⟩

theorem chosen {X : Four} {p : Nat} (h : Sources X (8*p)) :
    Seen X Arm.b ∨ Seen X low ∨ Seen X high := by
  by_cases a : Seen X Arm.b
  · exact Or.inl a
  by_cases b : Seen X low
  · exact Or.inr (Or.inl b)
  right;right
  apply Classical.byContradiction
  intro c
  obtain ⟨s,u⟩ := constant a
  obtain ⟨t,v⟩ := constant b
  obtain ⟨r,w⟩ := constant c
  exact nonlinear h (s+t+r) ⟨fun _ e => u _ (by omega),fun _ e => v _ (by omega),
    fun _ e => w _ (by omega)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
