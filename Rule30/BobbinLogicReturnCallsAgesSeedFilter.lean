import Rule30.BobbinLogicReturnCallsAgesSeed
import Rule30.BobbinLogicReturnNormal

/-! The two necessary cursor paths of an empty-pending active test
are independent of the simulated program. Their first high lists
differ by a uniform translation. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Seed
open Tail
open Drift (Sends)
open Action (act below)
set_option Elab.async false
set_option maxRecDepth 12000

def pass (w : Tape) :=
  act w (idle 80)=(finalPhase true 0).tail ∧
  Sends (outlet true false).tail (Normal.move 4 w) (finalPhase false 0).tail []

instance (w : Tape) : Decidable (pass w) := by
  unfold pass Sends
  infer_instance

theorem remove {s a t v : Tape} {i j : Digit} (h : Sends (i::s) a (j::t) v) :
    Sends s (send i a).ones t v := ⟨(List.cons.inj h.1).2,h.2⟩

variable {p : CTS.Program} {d : Tail.Plan p} {j : Fin p.size}

theorem paths (h : Closed d) (j : Fin p.size) : pass (seed d j) := by
  have g := ((h j).2 true).1
  let t := activeLast d j true
  have a : Sends (1::idle 80) t (4::(finalPhase true 0).tail) (d.active j true).data.last :=
    (g true).2
  have b : Sends (0::(outlet true false).tail) t (3::(finalPhase false 0).tail) [] :=
    (g false).2
  have z : (send 0 t).ones=Normal.move 4 (send 1 t).ones := Normal.add t 4 1
  exact ⟨(remove a).1,by have f := remove b; rw [z] at f; exact f⟩

def candidate (p : CTS.Program) (j : Fin p.size) (w : Tape) :=
  if pass w then check p j w else false

theorem filtered (ne : p.rules j≠[]) :
    (∃d : Tail.Plan p,Closed d) ↔ ∃w,candidate p j w=true := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨seed d j,by rw [candidate,if_pos (paths h j),complete h ne]⟩
  rintro ⟨w,h⟩
  rw [candidate] at h
  split at h
  · exact (search ne).mpr ⟨w,h⟩
  contradiction

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Seed
