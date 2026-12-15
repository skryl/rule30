import Rule30.TwoRenewPipelineEdit

/-!
On a high word with one post-write edit, the second subtraction
still acts on every bit of the real first output. The second borrow
also propagates correctly across the cut.
-/
namespace Rule30.Two.Renewal.Pipeline
open Binary (Mode Word active last advance)
open Feedback.Five Feedback Recurrent

def place (x : Row) (i : Nat) := frame x (8*i)
def modified (x : Row) (i n t : Nat) (j : Int) :=
  let r := place x i
  sample x i (3+t) j ++ run (flip r) t j :: sample (resume r) n (3+t) j

def revised (u : Word) (d : Bool) (v : Word) (m : Mode) :=
  let a := last u m
  transform u m ++ (!(d ^^ active a)) :: transform v (change d a)

def revisedExit (u : Word) (d : Bool) (v : Word) (m : Mode) := last v (change d (last u m))

theorem transfer_edit (u : Word) (d : Bool) (v : Word) (m : Mode) :
    last (revised u d v m) (negative (spill m))=
      negative (spill (revisedExit u d v m)) := by
  dsimp only [revised,revisedExit]
  rw [Binary.last_append,transfer,last,negative_step,Bool.not_not,←spill_change,transfer]

theorem borrow_edit (u : Word) (d : Bool) (v : Word) (m : Mode) :
    spill (revisedExit u d v m)=(spill m && decide (Binary.number (revised u d v m)=0)) := by
  have h := transfer_edit u d v m
  rw [debt_exact] at h
  exact (show ∀ a b, negative a=negative b → a=b by decide) _ _ h.symm

variable {x y : Row} {u v : Word} {m : Mode} {d : Bool}

theorem actual (h : (gate false d).Live x y (label m)) :
    flip x 2=(!(d ^^ active m)) ∧ cut x 3=(flip x 2 ^^ spill m) ∧
    cut x 3=(!run x 4 3) := by
  obtain ⟨_,e,t,g⟩ := higher h
  have a : flip x 2=(!(d ^^ active m)) := by simp [flip,toggle,e]
  have b : (flip x 3 || flip x 4)=spill m := by
    rw [flip,toggle,if_neg (by decide),toggle,if_neg (by decide),t]
  have r : cut x 3=(flip x 2 ^^ spill m) := by
    change (flip x 2 ^^ (flip x 3 || flip x 4))=_
    rw [b]
  refine ⟨a,r,?_⟩
  rw [r,a,g]
  cases (d ^^ active m) <;> cases spill m <;> decide

theorem Scan.revised (h : Scan x y (u++d::v) m) :
    Scan (Pipeline.resume (place x u.length)) y v (change d (last u m)) :=
  flip_gate h.suffix.first

theorem Scan.packet (h : Scan x y (u++d::v) m) :
    Held (frame (Pipeline.resume (place x u.length)) (8*v.length)) y
      (label (revisedExit u d v m)) := h.revised.resume

theorem Scan.both (h : Scan x y (u++d::v) m) :
    modified x u.length v.length 0 2=Pipeline.revised u d v m ∧
    modified x u.length v.length 1 3=minus (modified x u.length v.length 0 2) (spill m) := by
  obtain ⟨_,p⟩ := h.prefix
  obtain ⟨_,a,b⟩ := p.read
  obtain ⟨_,e,f⟩ := h.revised.read
  have j : (gate false d).Live (place x u.length) _ (label (last u m)) := h.suffix.first
  obtain ⟨l,r,_⟩ := actual j
  change run (flip (place x u.length)) 1 3=_ at r
  dsimp only [modified,Pipeline.revised,Nat.reduceAdd]
  rw [run,l,a,e,b,f,r,l,minus_append,minus_cons,Bool.not_not,←spill_change]
  exact ⟨rfl,rfl⟩

end Rule30.Two.Renewal.Pipeline
