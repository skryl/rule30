import Rule30.ForwardMuxProof

/-!
The interval to the reload is a function only of the phase and
the literal L and R. The load admits arbitrary Z, D and scratch
bits. Its operation length is the remainder of the phase. Taking
a preceding write in a proof does not require a backward tick in
the executing machine.
-/
namespace Rule30.ForwardMux
open RingScan
open ForwardWall (Through)

def gap (p : Phase) (x : Tape) := (read x).first.delay p
def Loaded (p : Phase) (x : Tape) := Through x (steps p.stem.testBit (gap p x)) 48
def compute (p : Phase) (x : Tape) := steps x (p.duration-gap p x)

variable {p : Phase} {x : Tape}

theorem Anchor.loaded (h : Anchor p x) : Loaded p (steps x (gap p x)) := by
  have a : read (steps x (gap p x))=read x := h.reload
  rw [Loaded,show gap p (steps x (gap p x))=gap p x from congrArg (fun v : Word => v.first.delay p) a]
  exact Through.time h _

theorem Anchor.compute (h : Anchor p x) :
    ForwardMux.compute p (steps x (gap p x))=steps x p.duration := by
  have a : read (steps x (gap p x))=read x := h.reload
  have e : gap p x<p.duration := ((read x).first.bounds p).2.2
  have m : gap p (steps x (gap p x))=gap p x := congrArg (fun v : Word => v.first.delay p) a
  rw [ForwardMux.compute,m,←steps_add,Nat.add_sub_of_le (Nat.le_of_lt e)]

theorem Loaded.previous (h : Loaded p x) :
    let y := passes x (gap p x)
    Anchor p y ∧ read y=read x := by
  let g := gap p x
  let v := read x
  let w := (v.seed p false).testBit
  let y := passes x g
  have m : Anchor p w ∧ read w=v := by
    have c := (v.seed_ok p false).2.2
    exact ⟨c.1,c.2.1⟩
  have t : read (steps w g)=read x := by
    have v : g=gap p w := by rw [gap,m.2];rfl
    rw [v]
    exact m.1.reload.trans m.2
  have f : Through y w 50 := by
    apply ForwardReach.backward (t:=g)
    rw [show steps y g=x from cancel x g]
    intro j e
    by_cases a : j≤48
    · exact (h _ a).trans (Through.time m.1 g j a).symm
    rcases (show j=49 ∨ j=50 by omega) with rfl|rfl
    · exact congrArg (fun w => w.first.left) t.symm
    exact congrArg (fun w => w.first.right) t.symm
  have a : Anchor p y := fun j e => (f j (by omega)).trans (m.1 _ e)
  have l : (read y).first=(read x).first := by
    change (read y).first=v.first
    rw [←m.2,read,read,f 49 (by decide),f 50 (by decide)]
  have d := a.reload
  rw [l] at d
  exact ⟨a,d.symm.trans (congrArg read (cancel x g))⟩

theorem Loaded.operation (h : Loaded p x) :
    Anchor p.next (compute p x) ∧ read (compute p x)=(read x).next p := by
  obtain ⟨a,d⟩ := h.previous
  have z : compute p x=steps (passes x (gap p x)) p.duration := by
    have q := a.compute
    have k : gap p (passes x (gap p x))=gap p x := by
      exact congrArg (fun v : Word => v.first.delay p) d
    rwa [k,cancel] at q
  rw [z,a.step.2,d]
  exact ⟨a.step.1,rfl⟩

theorem Loaded.again (h : Loaded p x) :
    let y := compute p x
    let z := steps y (gap p.next y)
    Loaded p.next z ∧ read z=(read x).next p :=
  ⟨h.operation.1.loaded,h.operation.1.reload.trans h.operation.2⟩

theorem Loaded.free (p : Phase) (w : Word) (s : Bool) :
    let x := steps (w.seed p s).testBit (w.first.delay p)
    Loaded p x ∧ read x=w := by
  have a := (w.seed_ok p s).2.2
  have t := a.1.loaded
  have m := a.1.reload
  unfold gap at t
  rw [a.2.1] at t m
  exact ⟨t,m⟩

end Rule30.ForwardMux
