import Rule30.LampStopBorrowDockWest

/-!
The stationary receiver is compatible with every ordinary serial
instruction cut. The alarm date is fixed by total length. A diagnostic
write at an intermediate cut changes the suffix computation without
moving that date or replacing any of the following instructions.
-/
namespace Rule30.LampStop.Borrow.Landing
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
open HiddenTile.Relay (put)
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open Script (Job ticks code value)

structure Plan (x : Row) (j : Int) (g : Bool) (v : List Job) (d : Nat) : Prop where
  raw : readAt x (j-1)=wire d (code v)
  live : readAt x (j+1) 0=(false,g)

def continuation (d n : Nat) := List.ofFn fun i : Fin n => post d i.val

variable {x : Row} {j : Int} {g q : Bool} {u v : List Job} {d k : Nat}

theorem Plan.regular (a : Plan x j g v d) : Port x j g (code v) :=
  ⟨fun i l => by rw [Nat.zero_add,a.raw,wire,dif_pos l],a.live⟩

theorem Plan.ports (a : Plan x j g v d) (n : Nat) :
    Port x j g (code v++continuation d n) := by
  refine ⟨?_,a.live⟩
  intro i l
  rw [Nat.zero_add,a.raw,wire]
  by_cases h : i<(code v).length
  · rw [dif_pos h,List.getElem_append_left h]
  rw [dif_neg h,List.getElem_append_right (by omega)]
  simp only [continuation,List.getElem_ofFn]

theorem planned (a : ∀n,Port x j g (code v++continuation d n)) : Plan x j g v d := by
  refine ⟨?_,(a 0).live⟩
  funext i
  have e := (a (i+1)).data i (by simp [continuation];omega)
  rw [Nat.zero_add] at e
  rw [e,wire]
  by_cases h : i<(code v).length
  · rw [dif_pos h,List.getElem_append_left h]
  rw [dif_neg h,List.getElem_append_right (by omega)]
  simp only [continuation,List.getElem_ofFn]

theorem Plan.cut (a : Plan x j g (u++v) d) :
    Plan (run x (ticks u)) (j-↑(ticks u)) (value g u) v d := by
  apply planned
  intro n
  have h := a.ports n
  rw [Script.code_append,List.append_assoc] at h
  simpa only [Script.size] using h.follow (Script.script_finish g u)

theorem Plan.write (a : Plan x j g v d) (b : Bool) :
    Plan (put x (j+1) b) j b v d :=
  planned (fun n => (a.ports n).write b)

theorem Plan.literal {f : Command.Op} (a : Plan x j g (.op f q::v) d) (b : Bool) :
    Plan (Command.set x j f b) j g (.op f b::v) d := by
  apply planned
  intro n
  have h := a.ports n
  rw [Script.code_cons,Job.code,List.append_assoc] at h ⊢
  exact Command.change h b

theorem Plan.set {f : Command.Op} (a : Plan x j g (.op f q::v) d)
    (h : Command.mask f=4) (b : Bool) :
    Plan (put x (j-3) b) j g (.op f b::v) d := by
  rw [←Command.single x j f b h];exact a.literal b

theorem Plan.reached (a : Plan x j g v d)
    (p : j=Dock.port d+↑(ticks v)) : Boundary x d (ticks v+1) (value g v) := by
  have z (n : Nat) : readAt x (j-1) (0+n)=wire d (code v) n := by rw [Nat.zero_add,a.raw]
  have r := deliver z a.live (Script.script_finish g v) (by rw [Script.size,p];omega)
  simpa only [Script.size,Nat.zero_add] using r

theorem Plan.detect (a : Plan x j g v d)
    (p : j=Dock.port d+↑(ticks v)) (l : ticks v+1+k=d) (s : Nat) :
    detector.fires (run x s) ↔ s+k=Dock.date d ∧ value g v=true :=
  (a.reached p).detect l s

theorem Plan.causal (a : Plan x j g (u++v) d)
    (p : j=origin d) (l : ticks (u++v)+1=d) (b : Bool) (s : Nat) :
    let y := run x (ticks u)
    let i := j-↑(ticks u)
    y (i+1)=value g u ∧
    (detector.fires (run (put y (i+1) b) s) ↔ s+ticks u=Dock.date d ∧ value b v=true) := by
  rw [Script.ticks_append] at l
  exact ⟨a.cut.regular.state,(a.cut.write b).detect (by rw [p,origin];omega) (by omega) s⟩

end Rule30.LampStop.Borrow.Landing
