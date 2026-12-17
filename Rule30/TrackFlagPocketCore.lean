import Rule30.TrackFlagSoloResult

/-! A failed comparison poisons the rest of the current square.
An exhausted appendant needs only its next phase. A nonempty
appendant determines that phase from its own source. -/
namespace Rule30.TrackPairRead.Pocket
open TrackFlag.Slate
open TrackFlag.Slate.Registers
open Wide (longest ruleLength)
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {p : CTS.Program}

inductive Pointer (p : CTS.Program) where
  | failed
  | idle (j : Fin p.size)
  | reading (j : Fin p.size) (k : Fin (p.rules j).length)

def keep (c : Core p) : Pointer p :=
  if c.ok then
    if h : c.offset.val<(p.rules c.source).length then
      .reading c.source ⟨c.offset.val,h⟩
    else .idle c.phase
  else .failed

def load : Pointer p → Core p
  | .failed => { origin p with ok := false }
  | .idle j => ⟨j,j,⟨longest p,Nat.lt_succ_self _⟩,true⟩
  | .reading j k =>
    ⟨rotate (p:=p) j,j,⟨k.val,by have := ruleLength p j;omega⟩,true⟩

def valid (c : Core p) :=
  c.offset.val<(p.rules c.source).length → c.phase=rotate (p:=p) c.source

theorem initial (p : CTS.Program) : valid (origin p) := by
  intro h
  exact False.elim (Nat.not_lt.mpr (ruleLength p _) h)

theorem loaded (s : Pointer p) : valid (load s) := by
  cases s with
  | failed => exact initial p
  | idle i => exact fun h => False.elim (Nat.not_lt.mpr (ruleLength p i) h)
  | reading i k => exact fun _ => rfl

theorem launching (c : Core p) (j : Nat) : valid (launch c j) := by
  have g := ruleLength p c.phase
  simp only [valid,launch]
  split <;> split <;> first | exact fun _ => rfl | omega

theorem consuming {c : Core p} (h : valid c) (x y : Nat) : valid (consume c x y) := by
  have g := ruleLength p c.source
  intro m
  apply h
  simp only [consume] at m
  split at m <;> omega

theorem decoding {c : Core p} (h : valid c) (x : Nat) : valid (decode c x) := by
  unfold decode
  apply consuming
  split
  · exact launching _ _
  split
  · exact initial p
  exact h

theorem pushing {s : Buffer p} (h : valid s.core) (b : Bool) : valid (push s b).1.core := by
  simp only [push]
  split
  · exact h
  exact decoding h _

def trim (s : State p) : State p :=
  if s.ok then s else { init p with ok := false }

theorem kept (c : Core p) (h : valid c) :
    trim (project (load (keep c)))=trim (project c) := by
  rw [keep]
  by_cases a : c.ok=true
  · rw [if_pos a]
    split
    · rename_i g
      simp only [load,project,suffix,h g,a]
    rename_i g
    have y := Nat.le_of_not_lt g
    simp only [load,project,suffix,List.drop_eq_nil_of_le (ruleLength p _),
      List.drop_eq_nil_of_le y,a]
  rw [if_neg a]
  simp [load,trim,project,a]

theorem cleaned (s : State p) : clean (trim s) ↔ clean s := by
  by_cases h : s.ok=true <;> simp [trim,h,clean]

theorem started (s : State p) (h : Nat) : trim (start (trim s) h)=trim (start s h) := by
  by_cases d : s.ok=true
  · rw [show trim s=s by simp [trim,d]]
  simp [trim,start,clean,d]

theorem taken (s : State p) (a b : Nat) : trim (take (trim s) a b)=trim (take s a b) := by
  by_cases d : s.ok=true
  · rw [show trim s=s by simp [trim,d]]
  simp [trim,take,d]

theorem unpacked (s : State p) (z : Nat) : trim (unpack (trim s) z)=trim (unpack s z) := by
  simp only [unpack]
  split <;> split
  · rfl
  · rw [←taken (start (trim s) _),started,taken]
  · rfl
  exact taken ..

def reduce (s : Pipe p) : Pipe p := {s with core := trim s.core}

theorem fed (s : Pipe p) (b : Bool) :
    (reduce (feed (reduce s) b).1,(feed (reduce s) b).2)=
    (reduce (feed s b).1,(feed s b).2) := by
  simp only [reduce,feed]
  split
  · simp [trim];split <;> simp_all
  simp only [ready,unpacked,Prod.mk.injEq,true_and]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,←cleaned (unpack (trim _) _),unpacked,cleaned]

end Rule30.TrackPairRead.Pocket
