import Rule30.WatchHeadCanalEdgeMoves

/-! The fixed table (0,1) at marked phase one. An arbitrary
number of earlier commands actually append. The only variable
input at each length is one physical Queue cell. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge.Writes

def encoding := code (fun w => select (w.take (w.length-1)) 0)
  (fun w => w.getLast?.getD false)
def slot (k : Nat) := select (Age.Writes.prior k) 0
def sender (k : Nat) (b : Bool) := (slot k).clock b (Age.Writes.tape k b)
def time (k : Nat) := 2*(slot k).u

variable (k : Nat) (b : Bool)

theorem installed : encoding.row (Age.Writes.tape k b)=(sender k b).x := by
  have e : (Age.Writes.tape k b).length-1=(Age.Writes.prior k).length := by simp [Age.Writes.tape]
  rw [encoding,placed,e,Age.Writes.tape,List.take_left]
  have q : (Age.Writes.prior k++[b]).getLast?=some b := by simp
  rw [q];rfl

theorem singleton :
    encoding.row (Age.Writes.tape k true)=flip (encoding.row (Age.Writes.tape k false)) (-↑(time k)) := by
  rw [installed,installed]
  exact (slot k).singleton

theorem sourceAlarm : detector.eventually (encoding.row (Age.Writes.tape k b)) ↔
    Halts CTS.next Age.Writes.goal.marked (Age.Writes.source k b) := by
  rw [installed]
  exact ((slot k).a.decides _ _).trans (Age.Writes.target k b).symm

theorem commands (i : Nat) (h : i≤2*k+1) :
    Age.Run Age.Writes.prog (sender k b) 0 i (Age.Pair.stamp Age.Writes.prog (Age.Writes.prior k) 0 i) :=
  earlier (Age.Writes.prior k) [] b i (by rw [Age.Writes.width];exact h)

theorem genuine (h : 15≤k) :
    let s := slot k
    let x := sender k b
    Age.Run Age.Writes.prog x 0 (2*k+1) s.u ∧
    Age.Writes.count (Age.Writes.source k b) (2*k+1)=k+1 ∧
    (∀ i<2*k+1, ¬Age.Writes.goal.marked (iterateSource CTS.next (Age.Writes.source k b) i)) ∧
    x.tap (6*k+4)+↑(time k)=0 ∧ x.row s.u (x.tap (6*k+4))=(!b) ∧
    (x.Mark 2 1 (x.row s.u) ↔ b=true) ∧
    (∀ t<time k, ¬detector.fires (run x.x t)) ∧
    (detector.fires (run x.x (time k)) ↔ b=true) ∧
    (detector.eventually x.x ↔ b=true) := by
  intro s x
  have d := inspected (Age.Writes.prior k) [] b (by rw [Age.Writes.width];omega)
  rw [Age.Writes.width,show 3*(2*k+1)+1=6*k+4 by omega] at d
  obtain ⟨g,q,r,y,v,f⟩ := d
  obtain ⟨e,z,l⟩ := Age.Writes.trace k [b]
  have a := g.endState (x.start (w:=Age.Writes.tape k b) rfl)
  rw [Age.Writes.tape,e] at a
  refine ⟨g,z,l,q,r,(x.mark (p:=Age.Writes.goal) a).symm.trans ?_,y,v,f⟩
  exact ⟨fun j => Option.some.inj j.2,fun j => ⟨rfl,congrArg some j⟩⟩

theorem test (v : Bool) :
    detector.fires (trial (run (encoding.row (Age.Writes.tape k b)) (time k)) 0 v) ↔ v=false := by
  rw [installed]
  exact (slot k).a.edit _ _ _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge.Writes
