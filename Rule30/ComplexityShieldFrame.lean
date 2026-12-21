import Rule30.ComplexityShieldPlate

/-! A fixed-width stage may leave a different inverse history on
every input. A spacer after it allows the next stage to see only a
fixed number of complete clock periods, independent of this choice. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Shield
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 3600000

variable {x s : Tape} {n i j k : Nat} {u v : Trace}
open Pair.Trio.Logic Store Flow Machine.Fixed
variable {b : Bool}

variable {f g : Tape → Tape} {w m d e : Nat}

/-- This is a condition on the constructor of the initial tape.
The time and width are specified independently of the input tape. -/
def Frame (f : Tape → Tape) (w d : Nat) : Prop :=
  ∀u : Trace, ∃(p : Tape → Tape) (v : Trace), Prefix p w ∧ v.length=d+u.length ∧
    ∀s, Repeat.unscan u (f s)=p (Repeat.unscan v s)

theorem Frame.plain (h : Prefix f w) : Frame f w 0 := by
  intro u
  exact ⟨_,_,Aligned.fixedInverse h u,by rw [Shift.span,Nat.zero_add],
    Aligned.stageInverse f w u⟩

theorem Frame.wait (v : Trace) : Frame (Repeat.unscan v) 0 v.length := by
  intro u
  exact ⟨id,v++u,append [],List.length_append,Aligned.consecutive u v⟩

theorem Frame.pulses (k : Nat) : Frame (reserve k) 0 (12*k) := by
  have h := Frame.wait (stack k)
  rw [stack,train_size] at h
  exact h

theorem Frame.thenDo (h : Frame f w d) (a : Frame g m e) :
    Frame (fun s=>f (g s)) (w+m) (d+e) := by
  intro u
  obtain ⟨p,v,b,l,q⟩ := h u
  obtain ⟨r,z,c,j,t⟩ := a v
  refine ⟨_,z,b.thenDo c,?_,fun s => ?_⟩
  · exact show z.length=d+e+u.length by omega
  rw [q,t]

theorem Frame.staged (h : Prefix f w) (a : Frame g m e) :
    Frame (fun s=>f (g s)) (w+m) e := by
  have r := (Frame.plain h).thenDo a
  rwa [Nat.zero_add] at r

theorem Frame.delay (h : Frame f w d) (k : Nat) :
    Frame (fun s=>f (reserve k s)) w (d+12*k) := h.thenDo (Frame.pulses k)

theorem Frame.inverse (h : Frame f w d) (v : Trace) :
    Frame (fun s=>f (Repeat.unscan v s)) w (d+v.length) := h.thenDo (Frame.wait v)

theorem Frame.separate (h : Frame f w d) (a : d+u.length=12*k) :
    ∃p : Tape → Tape, Prefix p (w+168*k) ∧
      ∀s, Repeat.unscan u (f (barrier k s))=p (reserve (10*k) s) := by
  obtain ⟨p,v,b,l,q⟩ := h u
  exact ⟨_,b.thenDo (wallSize v k),fun s => by rw [q,isolate (l.trans a)]⟩

theorem Frame.install (h : Frame f w (12*d)) (j : Nat) :
    ∃p : Tape → Tape, Prefix p (w+168*(d+j)) ∧
      ∀s, reserve j (f (barrier (d+j) s))=p (reserve (10*(d+j)) s) := by
  exact h.separate (u:=stack j) (by rw [stack,train_size,Nat.mul_add])

end Field.Shield
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
