import Rule30.ForwardLoomBendWheelWords

/-! A four-state automaton reads an arbitrary binary word. The maps
for its letters, acceptance test and final identity are installed
independently of the successive states. The same six site-zero samples
recognize acceptance, including for an empty word. -/
namespace Rule30.ForwardLoom.Bend.Wheel.Stop
open HiddenTile
open HiddenTile.Willow (Slot pair newer older)
open HiddenTile.Twig (Map Feed state)

structure Automaton where
  initial : Slot
  step : Slot → Bool → Slot
  accept : Slot → Bool

namespace Automaton
variable (a : Automaton) (w : List Bool)

def command : Feed := fun k i =>
  if h : k<w.length then a.step i w[k]
  else if k=w.length then (if a.accept i then 0 else 1) else i

def work : Job := ⟨a.command w,w.length+2,a.initial⟩
def code (a : Automaton) := compiler a.work

theorem scanned (k : Nat) (l : k≤w.length) :
    state (a.command w) 0 a.initial k=(w.take k).foldl a.step a.initial := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    rw [state,ih (by omega),Nat.zero_add,command,dif_pos (by omega),
      List.take_succ_eq_append_getElem (by omega),List.foldl_append]
    rfl

theorem reads (k : Nat) (l : k≤w.length) :
    let x := a.code.row w
    let i := (w.take k).foldl a.step a.initial
    head x k=older i ∧ waiting x k=newer i ∧ child x k=older i := by
  have h : Script (a.code.row w) (a.command w) 0 (w.length+2) a.initial :=
    compiler.starts a.work w
  dsimp only
  rw [←a.scanned w k l,(h.raw k (by omega)).2]
  exact ⟨(h.stored k (by omega)).1,(h.stored k (by omega)).2,(h.stored k (by omega)).1⟩

theorem correct (t : Nat) :
    alarm (run (a.code.row w)) t ↔
    t=period*(w.length+1)+24616 ∧ a.accept (w.foldl a.step a.initial)=true := by
  have h : Script (a.code.row w) (a.command w) 0 (w.length+2) a.initial :=
    compiler.starts a.work w
  rw [h.report,state,a.scanned w _ (by omega),List.take_length,Nat.zero_add,
    command,dif_neg (by omega),if_pos rfl]
  split
  · simp_all
  rename_i r
  simp [r,show (1:Slot)≠0 by decide]

theorem recognizes :
    (∃t,alarm (run (a.code.row w)) t) ↔ a.accept (w.foldl a.step a.initial)=true := by
  simp [a.correct w]

end Automaton
end Rule30.ForwardLoom.Bend.Wheel.Stop
