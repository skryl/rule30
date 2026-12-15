import Rule30.TwoSixValvePipeEngine

/-!
The operational dispatch has exactly one successor at every
reachable port. Its label, positions and acceptance line coincide
with the earlier arithmetic model, on the same Rule 30 trajectory.
-/
namespace Rule30.Two.Six.Valve.Pipe
open Ray (Table Label)
open Ray.Field (Board Calibrated)
open Log (address Holds)

variable {m : Nat} (p : Table m) (c : Ray.State m)

theorem step (n : Nat) :
    Dispatch (source p c) p (unit p c n) (unit p c (n+1)) := by
  let s := source p c
  let o := Ray.ROM.length m
  let a := Grid.date p c n
  let b := Grid.date p c (n+1)
  let q := (Grid.state p c n).layout.command
  let xs := (active p c n).2
  let tail := Grid.block p q.1
  let ds := sweep q.2 0 xs
  have h : Calibrated s := Valve.calibrated _
  have r : Head s := by
    have e := Valve.reusable (Log.input p c) 0
    rw [Log.after_zero] at e
    exact e
  have f := (Grid.ready p c n).fit
  have k := enough c n
  obtain ⟨w,g,x,j,i⟩ := data_at p c n
  change Holds (s.after a) o (w++xs) at g
  change Grid.frontier c n=address o (w++xs).length at i
  rw [i] at k
  have t := g.sent (Grid.legal p q.1)
  obtain ⟨d,_,_,y⟩ := t.time
  rw [Log.after_add] at y
  have e := transfer h g k (Grid.legal p q.1) y plain
  have t' : Holds (s.after (a+d)) o (w++xs++tail) := y ▸ t.result
  have l : 10≤address o (w++xs++tail).length := by
    simp only [address,List.length_append] at k ⊢
    omega
  have v : ds=(Finite.step p (active p c n)).2 := by
    unfold ds q xs
    rw [f.move];rfl
  have z : Log.send (s.after a) o (tail++ds)=s.after b := by
    rw [v]
    change Log.send ((source p c).after (Grid.date p c n)) _ _=
      (source p c).after (Grid.date p c (n+1))
    unfold source
    rw [←Grid.installed,←Grid.installed,
      show Grid.state p c (n+1)=Grid.step (Grid.state p c n) false from Log.next_step ..,
      Grid.board (Grid.ready p c n),(Grid.path f).normal]
    rfl
  have a' : Log.legal ds := by
    rw [v]
    exact Log.digits_legal (f.active.ready.data.ok.step p).2
  have y' : Log.send (s.after (a+d)) o ds=s.after b := by
    rw [←y]
    exact (Log.send_append _ _ tail ds).symm.trans z
  have t'' := (t'.sent a').result
  rw [y'] at t''
  have right : Grid.frontier c (n+1)=address o (w++xs++tail++ds).length := by
    have g' := (Grid.ready p c (n+1)).fit.count
    rw [Grid.installed] at g'
    rw [Grid.frontier,←(Grid.layout p c (n+1)).1,g']
    exact congrArg (address o) t''.limit
  have move := execute h r t' l f.active.ready.data.ok.2 (by decide : 0<6) q.2 y'
  rw [Dispatch,decision,progress]
  refine ⟨station s (address o (w++xs++tail).length) (a+d),checkpoint p c (n+1),?_,?_,rfl⟩
  · rw [show (unit p c n).port=checkpoint p c n from rfl,checkpoint,i]
    exact e
  rw [x,j,checkpoint,right]
  exact move

theorem deterministic (n : Nat) (v : Unit m) :
    Dispatch (source p c) p (unit p c n) v ↔ v=unit p c (n+1) :=
  ⟨fun h => h.unique (step p c n),fun h => h.symm ▸ step p c n⟩

end Rule30.Two.Six.Valve.Pipe
