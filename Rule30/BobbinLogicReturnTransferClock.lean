import Rule30.BobbinLogicReturnTransferStages

/-! The timer has an observable first exit from cursor four. The
other fields may carry arbitrary accumulator values and arbitrary
programs. They cannot mask the date of this event. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
open Action (act below rep)
open Drift (Sends Wait flat)
set_option Elab.async false
set_option maxRecDepth 6000

def Fires (s : State) (y : Nat) :=
  (∀i,i≤15*y → (turns s i).write=4) ∧ (turns s (15*y+1)).write≠4

theorem waiting {d : Tape} {y : Nat} (g : ready d y) (x m : Nat) (s : State) :
    Wait (15*y) (state d x m s).ones (state trigger (x+y) (m+y) s).ones := by
  induction y generalizing d x m with
  | zero =>
    have e : d=trigger := g.2
    rw [e]
    exact ⟨rfl,rfl⟩
  | succ y ih =>
    obtain ⟨v,h,f⟩ := peel g
    have a := (h.join (add 4 (by decide) x)).join (save (safe_banks (steer 3 s.write s.ones)) m)
    rw [Wait,show 15*(y+1)=15+15*y by omega,Drift.flat.add]
    have z := ih f (x+1) (m+1)
    rw [Nat.succ_add,Nat.succ_add] at z
    exact Sends.thenRun a z

theorem intact {u v : Tape} {k : Nat} (g : Wait k u v) (i : Nat) (e : i≤k) :
    (turns ⟨4,u⟩ i).write=4 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
  have a := g.1
  rw [Drift.flat.add,Action.extend] at a
  have l := (List.append_inj a (Action.length _ _)).1
  have h := Scale.closes (p:=4) (q:=4) (a:=u) (i:=flat i) (by
    rw [l,Drift.flat,←List.replicate_succ]
    exact List.replicate_succ')
  rw [Drift.flat,List.length_replicate] at h
  exact congrArg State.write h

theorem signal (x m : Nat) (s : State) :
    (turn (state trigger x m s)).write=0 := by
  have g := (start.join (accumulated x)).join (run m s)
  have h : act (state trigger x m s).ones input=decode++[s.write] := g.1
  rw [input,act] at h
  exact (List.cons.inj h).1

theorem fires {d : Tape} {y : Nat} (g : ready d y) (x m : Nat) (s : State) :
    Fires (state d x m s) y := by
  refine ⟨intact (waiting g x m s),?_⟩
  rw [turns,transfer g,signal]
  decide

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
