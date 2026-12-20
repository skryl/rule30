import Rule30.TrackSpoolSpindleWatchFourRailCause

/-!
A count or a toggle sees one extra literal bit. Edit only this bit
at a chosen instruction. Every subsequent command, including the
infinite transport, then processes the corresponding alternative.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail
open Ruler (frame)
open StripPlan (Part)
open Third (revised)
set_option maxRecDepth 7600
set_option maxHeartbeats 7200000

def command (count c : Bool) : Instruction := if count then .count c else .toggle c

variable {x : Row} {j : Int} {q : State} {ps : List Part} {c : Bool}

theorem substituted (count d : Bool) (h : Port x j q)
    (s : StripPlan.Ready x j ((command count c).parts++ps)) :
    let z := frame (revised x j d) (command count c).cost
    let r := j-↑(StripPlan.width (command count c).parts)
    x (j-5)=c ∧ revised x j d (j-5)=d ∧ (∀i,i≠j-5 → revised x j d i=x i) ∧
    Port z r (Instruction.eval q (command count d)) ∧ StripPlan.Ready z r ps := by
  cases count
  · change StripPlan.Ready x j ((Third.plate c::compile Third.rotate)++ps) at s
    rw [List.cons_append] at s
    obtain ⟨a,b,g,u,v⟩ := Third.edit h s d
    have y := transform u.port v
    rw [←Ruler.add,show j-29-69=j-98 by omega] at y
    exact ⟨a,b,g,y⟩
  change StripPlan.Ready x j (Third.plate c::Third.meter::ps) at s
  obtain ⟨a,b,g,_,u,v⟩ := Third.controlled h s d
  exact ⟨a,b,g,u.port,v⟩

theorem changed (stage : Stage) (u v : Program) (b count c d : Bool) :
    let w := u++(command count c::v)
    let z := frame (seed stage w b) (atTick stage u)
    let j := atRay stage w u
    let y := revised z j d
    let q := value (input stage b) u
    z (j-5)=c ∧ y (j-5)=d ∧ (∀i,i≠j-5 → y i=z i) ∧
    ∀n,Active (frame y ((command count c).cost+ticks (rest stage w v)+18*n))
      (dest stage w-↑(32*n:Nat)) (value (Instruction.eval q (command count d)) v) := by
  let w := u++(command count c::v)
  obtain ⟨h,g⟩ := startAfter stage u (command count c::v) b
  have a (n : Nat) := substituted (c:=c) count d h
    (show StripPlan.Ready _ _ ((command count c).parts++(plates (rest stage w v)++[last n])) by
      rw [←List.append_assoc]
      exact g n)
  refine ⟨(a 0).1,(a 0).2.1,(a 0).2.2.1,?_⟩
  have r := finish (w:=rest stage w v) (a 0).2.2.2.1 (fun n => (a n).2.2.2.2)
  have l : width (aligned stage w)=width u+StripPlan.width (command count c).parts+
      width (rest stage w v) := by
    have e : aligned stage w=u++[command count c]++rest stage w v := by
      simp [w,aligned,rest,List.append_assoc]
    rw [e,(join _ _).2,(join _ _).2]
    simp [width,plates]
  have y : atRay stage w u-↑(StripPlan.width (command count c).parts)-
      ↑(width (rest stage w v))=dest stage w := by
    unfold atRay launch
    omega
  have f (r : State) : value r (rest stage w v)=value r v := by
    unfold value rest
    rw [List.foldl_append]
    exact (waits _ _).2
  rw [←Ruler.add,y,f] at r
  intro n
  rw [Ruler.add]
  exact r.forever n

end Rule30.TrackSpool.Spindle.Watch.Four.Rail
