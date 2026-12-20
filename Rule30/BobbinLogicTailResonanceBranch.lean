import Rule30.BobbinLogicTailResonanceHandoff

/-! The earlier call's surviving register drives a branch. A selected
offset is added to the register before the second test. No input slot
in the second call is set by the installer after reading the count. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Memory
open Subst
open Mirror.Latch (writeState state)
open Rotate (Later)
open Action (rep)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxHeartbeats 650000

def drive (f : Bool → Tape) (n : Nat) :=
  State.mk 4 (Ramp.block f++(rep [3] n++Launch.trigger))

theorem reduced (f : Bool → Tape) (n : Nat) (j : Bool)
    (h : n%5=Ramp.label j) :
    turns (drive f n) (Launch.delay j)=⟨0,f j⟩ := by
  have d : send 4 (rep [3] n)=send 4 (Launch.cut j) := by
    have e (k : Nat) : rep [3] k=Drift.shifts k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [rep,ih,Drift.shifts,Drift.shifts,List.replicate_succ];rfl
    rw [e,Drift.moved]
    have a : phase n=phase (Ramp.label j) := by
      apply Fin.ext
      change n%5=Ramp.label j%5
      rw [h];cases j <;> rfl
    rw [a];cases j <;> rfl
  have same : turn (drive f n)=turn ⟨4,Ramp.block f++Launch.cut j++Launch.trigger⟩ := by
    have first : send 4 (rep [3] n++Launch.trigger)=
        send 4 (Launch.cut j++Launch.trigger) := by rw [send.append,d,send.append]
    have in4 : (send 4 (Ramp.block f)).write=4 := by
      have k := (Ramp.fire (b:=false) (k:=0) (by rfl) f).1
      exact (List.cons.inj (show (send 4 (Ramp.block f)).write::_=4::_ from k)).1
    change send 4 (Ramp.block f++(rep [3] n++Launch.trigger))=
      send 4 (Ramp.block f++Launch.cut j++Launch.trigger)
    rw [List.append_assoc,send.append,in4,first,send.append 4 (Ramp.block f),in4]
  have a := Launch.branch j f
  have q : Launch.delay j=1+(Launch.delay j-1) := by unfold Launch.delay;omega
  rw [q,turns.add] at a ⊢
  exact (congrArg (fun s => turns s (Launch.delay j-1)) same).trans a

def prepare := writeState 2 ⟨4,Launch.trigger⟩
def test (f : Bool → Tape) (d : Nat) : State :=
  ⟨2,prepare++(Ramp.block f++rep [3] d)⟩

def reader (f : Bool → Bool → Tape) (d : Bool → Nat) :=
  program (fun i => test (f i) (d i))

theorem writeTest (f : Bool → Bool → Tape) (d : Bool → Nat) (b : Bool) (n : Nat) :
    Later (entry (reader f d) b n) (drive (f b) (d b+n)) := by
  have a : turns (entry (reader f d) b n) (Launch.delay b+1)=
      ⟨2,prepare++(Ramp.block (f b)++rep [3] (d b+n))⟩ := by
    rw [reader,advanced]
    change State.mk 2 ((prepare++(Ramp.block (f b)++rep [3] (d b)))++rep [3] n)=_
    rw [List.append_assoc,List.append_assoc,rep.add]
  rw [drive,←List.append_assoc]
  exact Rotate.after (nonempty _ _ _) (Nat.succ_pos _) a (state 2 ⟨4,Launch.trigger⟩)

theorem dispatch (f : Bool → Bool → Tape) (d : Bool → Nat) (b j : Bool) (n : Nat)
    (h : (d b+n)%5=Ramp.label j) :
    Later (entry (reader f d) b n) ⟨0,f b j⟩ := by
  apply (writeTest f d b n).trans
  intro w t hw
  have nz : (drive (f b) (d b+n)).ones≠[] := by
    have e : Launch.trigger≠[] := by decide +kernel
    simp [drive,e]
  obtain ⟨s,a,g⟩ := Rotate.strict hw nz
    (show 0<Launch.delay j by unfold Launch.delay;omega)
  exact ⟨s,a,g.trans (reduced _ _ _ h)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Memory
