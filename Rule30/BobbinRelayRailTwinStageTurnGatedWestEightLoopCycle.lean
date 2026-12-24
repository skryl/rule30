import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLoopPeriod

/-! Any nonempty list of instructions can repeat forever.
All data for that list use exactly the same two backgrounds. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Loop
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {n : Nat} (code : Fin (n+1) → Op)

def ring : Control (n+1) where
  op := code
  next i := ⟨(i.val+1)%(n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def position (t : Nat) : Fin (n+1) := ⟨t%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem address (t : Nat) : phase (ring code) 0 t=position t := by
  induction t with
  | zero => apply Fin.ext; simp [phase,position]
  | succ t ih =>
    rw [phase,ih]
    apply Fin.ext
    change (t%(n+1)+1)%(n+1)=(t+1)%(n+1)
    rw [Nat.mod_add_mod]

def row (w : Nat) := boot (ring code) 0 w

theorem schedule (w t : Nat) :
    At (ring code) (position t) (Rule30.run (row code w) (8*t)) (0-↑t) ∧
    East (Rule30.run (row code w) (8*t)) (0-↑t)
      (compute (trace (ring code) 0 t) w) ∧
    Rule30.run (row code w) (8*(t+1)) (0-↑(t+1:Nat))=
      call (code (position t)) (compute (trace (ring code) 0 t) w%256) := by
  rw [←address code]
  have v := invariant (ring code) 0 w t
  exact ⟨v.1,v.2,gate (ring code) 0 w t⟩

theorem background :
    ∃s p : Nat,0<p ∧ s+p≤2^(16*(n+1))+1 ∧
      ∀w v : Nat,∀i≥s,row code w (-1-↑(i+p:Nat))=row code v (-1-↑i) := by
  obtain ⟨s,p,h,b,g⟩ := periodic (ring code)
  refine ⟨s,p,h,b,?_⟩
  intro w v i e
  have a (u k : Nat) : row code u (-1-↑k)=tape (ring code) 0 k :=
    place (ring code) 0 (seed u) _
  rw [a,a,g _ _ e]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Loop
