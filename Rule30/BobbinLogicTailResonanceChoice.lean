import Rule30.BobbinLogicTailResonancePort

/-! Merge two live registers, or let one choose a new operation on
the other. The first selector is a single literal bit. The second
selector is computed on the orbit from the first register. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Memory.Port
open Subst
open Mirror.Latch (writeState state)
open Rotate (Later)
open Action (rep)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxHeartbeats 750000

def adapter := writeState 2 ⟨1,start⟩
def chooser (f : Bool → Tape) (g : Tape) (d : Nat) (b : Bool) :=
  if b then g else writeState 4 ⟨2,hook++(Ramp.block f++rep [3] d)⟩
def load (f : Bool → Tape) (g : Tape) (d : Nat) (b : Bool) (n m : Nat) :=
  initial (chooser f g d) b adapter n m
def switched (f : Bool → Tape) (k m : Nat) :=
  State.mk 4 (Ramp.block f++(rep [3] k++wire m))

theorem add (f : Bool → Tape) (g : Tape) (d n m : Nat) :
    turns (load f g d true n m) 11=⟨1,g++data (n+m)⟩ := by
  rw [load,show 11=Launch.delay true by rfl,run]
  change State.mk 1 (g++(data n++[]++data m))=_
  rw [List.append_nil,data,data,data,rep.add]

theorem turnOnce (f : Bool → Tape) (g : Tape) (d n m : Nat) :
    turns (load f g d false n m) (Launch.delay false+1)=
      ⟨1,hook++((Ramp.block f++rep [3] (d+n))++(start++data m))⟩ := by
  rw [turns,load,run]
  change send 4 (writeState 4 ⟨2,hook++(Ramp.block f++rep [3] d)⟩++
    (data n++adapter++data m))=_
  rw [List.append_assoc (data n),send.append,state]
  change pre _ (send 2 (data n++(adapter++data m)))=_
  rw [send.append,output]
  change pre _ (pre (rep [3] n) (send 2 (writeState 2 ⟨1,start⟩++data m)))=_
  rw [send.append,state]
  change pre _ (pre _ (pre start (send 1 (data m))))=_
  rw [output]
  simp only [pre,List.append_assoc,rep.add]
  rfl

theorem nonempty (f : Bool → Tape) (g : Tape) (d n m : Nat) :
    (load f g d false n m).ones≠[] := by
  rw [load,installed]
  have h : finish≠[] := by decide +kernel
  simp [cable,h]

theorem writeSelector (f : Bool → Tape) (g : Tape) (d n m : Nat) :
    Later (load f g d false n m) (switched f (d+n) m) := by
  have a := Rotate.after (nonempty f g d n m) (Nat.succ_pos _)
    (turnOnce f g d n m) (state 1 ⟨4,finish⟩)
  simpa only [switched,wire,List.append_assoc] using a

theorem applySelector (f : Bool → Tape) (k m : Nat) (j : Bool)
    (h : k%5=Ramp.label j) :
    turns (switched f k m) (Launch.delay j)=Memory.result f j m := by
  have e (n : Nat) : rep [3] n=Drift.shifts n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [rep,ih,Drift.shifts,Drift.shifts,List.replicate_succ];rfl
  have d : send 4 (rep [3] k)=send 4 (Launch.cut j) := by
    rw [e,Drift.moved]
    have a : phase k=phase (Ramp.label j) := by
      apply Fin.ext
      change k%5=Ramp.label j%5
      rw [h];cases j <;> rfl
    rw [a];cases j <;> rfl
  have same : turn (switched f k m)=turn (entry f j m) := by
    have first : send 4 (rep [3] k++wire m)=send 4 (Launch.cut j++wire m) := by
      rw [send.append,d,send.append]
    have in4 : (send 4 (Ramp.block f)).write=4 := by
      have g := (Ramp.fire (b:=false) (k:=0) (by rfl) f).1
      exact (List.cons.inj (show (send 4 (Ramp.block f)).write::_=4::_ from g)).1
    rw [entry,Memory.installed]
    change send 4 (Ramp.block f++(rep [3] k++wire m))=
      send 4 (Ramp.block f++(Launch.cut j++wire m))
    rw [send.append,in4,first,send.append 4 (Ramp.block f),in4]
  have a : turns (entry f j m) (Launch.delay j)=Memory.result f j m := Memory.run _ _ _
  have q : Launch.delay j=1+(Launch.delay j-1) := by unfold Launch.delay;omega
  rw [q,turns.add] at a ⊢
  exact (congrArg (fun s => turns s (Launch.delay j-1)) same).trans a

theorem readOther (f : Bool → Tape) (g : Tape) (d n m : Nat) (j : Bool)
    (h : (d+n)%5=Ramp.label j) :
    Later (load f g d false n m) (Memory.result f j m) := by
  apply (writeSelector f g d n m).trans
  intro w t a
  have nz : (switched f (d+n) m).ones≠[] := by
    have e : finish≠[] := by decide +kernel
    simp [switched,wire,e]
  obtain ⟨s,p,b⟩ := Rotate.strict a nz
    (show 0<Launch.delay j by unfold Launch.delay;omega)
  exact ⟨s,p,b.trans (applySelector _ _ _ _ h)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Memory.Port
