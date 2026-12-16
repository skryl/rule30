import Rule30.DoubleRelayBobbinTrackPulseSlotEncoding

/-! The six-rule tag program. In a first sweep each independent pair
writes six or twelve cells. Every selected record contributes a
generated high to the second sweep, at phase four or five. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot.Source
set_option Elab.async false

abbrev Word := List Bool
def blank : Word := [false,false,false,false,false,false]
def live : Word := [false,false,false,false,true,false]
def stop : Word := [false,false,false,false,false,true]

def program : CTS.Program where
  size := 6
  positive := by decide
  rules i := match i.val with
    | 0 => [false]
    | 1 => live
    | 2 => [false]
    | 3 => [false,false,false,false,false]
    | 4 => live
    | _ => blank

def record (q : Pair) : Word := [q.1,q.2,!q.1,true,false,false]
def birth (q : Pair) : Word :=
  if q.2 then (if q.1 then stop else live) ++ blank else blank
def write (q : Pair) : Word := if q.2 then (if q.1 then blank else live) else []
def keep (q : Pair) : Word := if q=(false,true) then live else []

abbrev initial (w : Word) := CTS.initial program w
abbrev after (w : Word) (t : Nat) := iterateSource CTS.next (initial w) t
def Sweep (u v : Word) := ∀r : Word,after (u++r) u.length=initial (r++v)

theorem add (x : CTS.Config program) (m n : Nat) :
    iterateSource CTS.next x (m+n)=iterateSource CTS.next (iterateSource CTS.next x m) n := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [Nat.succ_add,iterateSource,iterateSource]; exact ih _

variable {u v r s : Word}

theorem Sweep.result (g : Sweep u v) : after u u.length=initial v := by
  simpa using g []

theorem Sweep.empty : Sweep [] [] := by
  intro w
  simp [after,iterateSource]

theorem Sweep.combine (a : Sweep u v) (b : Sweep r s) : Sweep (u++r) (v++s) := by
  intro w
  rw [List.length_append,List.append_assoc,after,add]
  change iterateSource CTS.next (after (u++(r++w)) u.length) r.length=_
  rw [a (r++w),List.append_assoc]
  exact (b (w++v)).trans (by rw [List.append_assoc])

theorem many {f h : Pair → Word} (g : ∀q,Sweep (f q) (h q)) (w : List Pair) :
    Sweep (w.flatMap f) (w.flatMap h) := by
  induction w with
  | nil => exact Sweep.empty
  | cons p w ih => exact (g p).combine ih

theorem born (q : Pair) : Sweep (record q) (birth q) := by
  intro r
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [after,record,birth,initial,iterateSource,CTS.initial,CTS.next,
      program,blank,live,stop,List.append_assoc] <;> rfl

theorem blankStep : Sweep blank [] := by
  intro r
  simp [after,initial,iterateSource,CTS.initial,CTS.next,program,blank,live,stop,List.append_assoc] <;> rfl

theorem liveStep : Sweep live live := by
  intro r
  simp [after,initial,iterateSource,CTS.initial,CTS.next,program,blank,live,stop,List.append_assoc] <;> rfl
theorem stopStep : Sweep stop blank := by
  intro r
  simp [after,initial,iterateSource,CTS.initial,CTS.next,program,blank,live,stop,List.append_assoc] <;> rfl

theorem written (q : Pair) : Sweep (birth q) (write q) := by
  rcases q with ⟨a,b⟩
  cases b
  · exact blankStep
  cases a
  · exact liveStep.combine blankStep
  exact stopStep.combine blankStep

theorem kept (q : Pair) : Sweep (write q) (keep q) := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b
  · exact Sweep.empty
  · exact liveStep
  · exact Sweep.empty
  · exact blankStep

theorem repeatStep (q : Pair) : Sweep (keep q) (keep q) := by
  unfold keep
  split
  · exact liveStep
  exact Sweep.empty

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot.Source
