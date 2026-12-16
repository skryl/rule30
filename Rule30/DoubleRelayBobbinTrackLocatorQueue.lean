import Rule30.DoubleRelayBobbinTrackLocatorSurvey

/-! Read any late suffix of a Queue board, with neither tape nor epoch supplied. The output is the complete original input and the actual start time of the recording. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Locator
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
open Origin (core place Stream record back)
set_option Elab.async false

abbrev Samples := Origin.Samples

def read (p : CTS.Program) (q : Samples) : Option (Word × Nat) :=
  (survey (core p) (Origin.signal q) (q.length-1)).map fun z => (Origin.decode p z.1,z.2)

def tape (p : CTS.Program) (w : Word) (s B : Nat) : Samples :=
  Origin.clip (run ((Queue.code p).row w) s) (B+1)

def westSpan (p : CTS.Program) (w : Word) (s : Nat) := extent (Queue.stamp p w) s

variable {p : CTS.Program} {u w : Word} {s t B : Nat}

theorem rooted (p : CTS.Program) : Clock.Root (core p) :=
  ⟨(Origin.left p).2,(Origin.left p).1⟩

theorem shot_eq (p : CTS.Program) (w : Word) :
    ((Queue.code p).row w)=shot (core p) (Queue.stamp p w) := by
  rw [Queue.encoded,Queue.prepared]
  rfl

theorem length (p : CTS.Program) (w : Word) (s B : Nat) :
    (tape p w s B).length=B+1 := List.length_ofFn

theorem prefixEq (p : CTS.Program) (w : Word) (s B : Nat) :
    Paired (Origin.signal (tape p w s B)) (log (core p) (Queue.stamp p w) s) B := by
  intro i l
  have d := length p w s B
  rw [Origin.signal,List.getElem?_eq_getElem (by omega)]
  simp only [tape,Origin.clip,List.getElem_ofFn,Option.getD_some,log,shot_eq]

theorem precise (l : westSpan p w s≤B) (h : read p (tape p w s B)=some (u,t)) :
    (u,t)=(w,s) := by
  rw [read,length,Nat.add_sub_cancel,bounded _ (prefixEq p w s B)] at h
  cases f : survey (core p) (log (core p) (Queue.stamp p w) s) B with
  | none => rw [f] at h;contradiction
  | some y =>
    obtain ⟨b,j⟩ := y
    have d := sound (rooted p) l f
    rw [f,d] at h
    simp only [Option.map,Origin.recovered] at h
    exact (Option.some.inj h).symm

theorem complete (l : budget (westSpan p w s)≤B) :
    read p (tape p w s B)=some (w,s) := by
  rw [read,length,Nat.add_sub_cancel,bounded _ (prefixEq p w s B),settled (rooted p) l]
  simp only [Option.map,Origin.recovered]

theorem unique (h : ∀i : Nat,record (run ((Queue.code p).row w) s) i=
    record (run ((Queue.code p).row u) t) i) :
    w=u ∧ s=t := by
  simp only [shot_eq] at h
  have z := permanent (a:=Queue.stamp p w) (b:=Queue.stamp p u) (s:=s) (t:=t)
    (rooted p) (funext h)
  exact ⟨Origin.injective z.1,z.2⟩

end Rule30.DoubleRelay.Bobbin.Track.Locator
