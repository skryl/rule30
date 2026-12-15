import Rule30.ForwardLoomRecordWeights

/-! Two raw runs of U frames separated by either D or E. On an
equal pair the separating symbol can undergo arbitrarily many
rewrites before it controls the physical detector. -/
namespace Rule30.SparseTag.Depth
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)
open Duel (tag)

def group (m : Nat) := letters (units m)
def arm (m : Nat) (b : Bool) := group m++[tag b]
def line (m n : Nat) (b : Bool) := arm m b++arm n true
def raw (m n : Nat) (b : Bool) := inputs (line m n b)
def size (m n : Nat) := 14*(m+n+2)
def stage (m : Nat) (b : Bool) := atPhase 0 (stream (line m m b))

variable (m n : Nat) (b : Bool)

theorem count : (group m).length=m := by simp [group,letters,units]

theorem add : group (m+n)=group m++group n := by
  simp [group,letters,units]

theorem length : (raw m n b).length=size m n := by
  have h (xs : Line) : (inputs xs).length=14*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have e : (frame x).length=14 := by
        cases x with
        | none => decide
        | some y => cases y <;> decide
      rw [show inputs (x::xs)=frame x++inputs xs from rfl,List.length_append,e,ih,
        List.length_cons];omega
  rw [raw,h,line,arm,arm,size]
  simp only [List.length_append,List.length_cons,List.length_nil,count]
  omega

theorem low : line m n false=closed (body m n) := by
  simp [line,arm,group,closed,body,letters,tag]

theorem high : line m n true=book [units m,units n] := by
  simp [line,arm,group,book,closed,tag]

theorem source : Reaches (CTS.initial program (raw m n b)) ↔ m≠n ∨ b=true := by
  cases b
  · have e : raw m n false=left m++right n := by
      simp [raw,line,arm,group,left,right,closed,tag,inputs]
    rw [e,separate];simp
  apply iff_of_true _ (Or.inr rfl)
  rw [raw,show CTS.initial _ _=atPhase 0 (inputs (line m n true)) from rfl,
    (load _).whole,false_or,high]
  apply (signal _).mpr
  intro z
  have h := z (units m) (List.mem_cons_self ..)
  rw [rank,drop] at h
  omega

theorem regularity {L : Bits → Prop} (h : ∀ i j c,L (raw i j c) ↔
    Reaches (CTS.initial program (raw i j c))) :
    ¬ Rotor.Front.Pair.Compass.Ring.Peak.Color.regular L := by
  apply nonregular
  intro i j
  rw [show left i++right j=raw i j false by simp [raw,line,arm,group,left,right,closed,tag,inputs]]
  exact h _ _ _

end Rule30.SparseTag.Depth
