import Rule30.DoubleRelayBobbinTrackPulseSlotHalt

/-! Locate the generated high and its new write on the second sweep.
The command can have an unbounded prefix and suffix. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot.Source
set_option Elab.async false

def offset (a : Bool) := if a then 5 else 4
def phase (a : Bool) : Fin program.size := ⟨offset a,by cases a <;> decide⟩

def atRecord (u : List Pair) (q : Pair) (v : List Pair) :=
  (input (u++q::v)).length+(u.flatMap birth).length

def rank (u : List Pair) (a : Bool) (v : List Pair) :=
  atRecord u (a,true) v+offset a

def pending (u : List Pair) (a : Bool) (v : List Pair) : Word :=
  (if a then [] else [false]) ++ blank ++ (v.flatMap birth ++ u.flatMap write)

theorem firstSweep (w : List Pair) :
    after (input w) (input w).length=initial (w.flatMap birth) := (many born w).result

theorem nextRecord (u : List Pair) (q : Pair) (v : List Pair) :
    after (input (u++q::v)) (atRecord u q v) =
      initial (birth q ++ (v.flatMap birth ++ u.flatMap write)) := by
  rw [atRecord,after_add,firstSweep,List.flatMap_append,List.flatMap_cons]
  exact ((many written u) (birth q ++ v.flatMap birth)).trans (by rw [List.append_assoc])

theorem command (u : List Pair) (a : Bool) (v : List Pair) :
    after (input (u++(a,true)::v)) (rank u a v) =
      ⟨phase a,true::pending u a v⟩ := by
  rw [rank,after_add,nextRecord]
  cases a <;> rfl

theorem appendant (u : List Pair) (a : Bool) (v : List Pair) :
    (after (input (u++(a,true)::v)) (rank u a v+1)).tape=
      pending u a v ++ (if a then blank else live) := by
  rw [after_add,command]
  cases a <;> rfl

theorem size (w : List Pair) : (input w).length=6*w.length := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change (record p++input w).length=_
    rw [List.length_append,ih,List.length_cons,show (record p).length=6 by rfl]
    omega

theorem lowWidth (w : Word) : ((low w).flatMap birth).length=6*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (birth (a,false)++(low w).flatMap birth).length=_
    rw [List.length_append,ih,List.length_cons,show (birth (a,false)).length=6 by rfl]
    omega

theorem index (u : Word) (a : Bool) (v : Word) :
    rank (low u) a (low v) = 6*(u.length+v.length+1)+6*u.length+4+a.toNat := by
  rw [rank,atRecord,size,List.length_append,List.length_cons,lowWidth,low,low,
    List.length_map,List.length_map]
  cases a <;> simp [offset] <;> omega

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot.Source
