import Rule30.ForwardLoomParcelCode

/-! In the source with the productive opening, the write at tick
16 is the first 0001. The next raw choice optionally appends a
second 0001 and controls the phase of every following command. -/
namespace Rule30.ForwardLoom.Parcel
open Seam Cycle

def source (b : Bool) (w : Word) := Harvest.source (b::w)
def age (b : Bool) (w : Word) := Harvest.age (b::w)+1
def queued (b : Bool) (w : Word) := Harvest.readTime (b::w) [b] b.toNat
def issue (b : Bool) := if b then loop else []
def decode (X : Row) := if X 3 then returned X else []

theorem entered (b : Bool) : Harvest.Visits [b] b b.toNat := by
  cases b
  · exact Harvest.Visits.snoc (b:=false) .nil rfl
  exact Harvest.Visits.snoc (b:=true) .nil rfl

theorem queue (b : Bool) (w : Word) :
    let X := Parcel.input b w
    let Y := run X 76
    let s := Parcel.source b w
    returned (run X 16)=issued (Seam.after s (Harvest.steps (b::w)+3)) ∧
    returned Y=packet b ∧ decode Y=issue b ∧
    decode Y=issued (Seam.after s (Parcel.age b w)) ∧
    (Seam.after s (queued b w)).tape=Harvest.records w++returned (run X 16)++decode Y := by
  have d : decode (run (Parcel.input b w) 76)=issue b := by
    have a := actual b w
    have r := a
    simp only [returned,packet,List.cons.injEq,and_true] at r
    rw [decode,r.2.2.2,a]
    cases b <;> rfl
  have a : (Seam.after (Parcel.source b w) (queued b w)).tape=
      Harvest.records w++loop++pile b.toNat := by
    have e := (Parcel.entered b).path w
    rw [List.singleton_append] at e
    rw [Parcel.source,queued,e.same];rfl
  dsimp only
  rw [Parcel.first,d,a,actual,Parcel.source,Harvest.initialIssue,Parcel.age,
    Seam.combine,(Harvest.ready _).same]
  cases b <;> simp [issue,pile,issued,entry,train,node,opt,pair,pad,Seam.after,iterateSource,CTS.next,phase,program,loop]

theorem next (b : Bool) (w : Word) :
    Harvest.report true (b::w)=(Harvest.report b w).map Nat.succ := by
  have h := (Parcel.entered b).offset w
  rw [List.singleton_append,List.length_singleton] at h
  rw [h]
  cases Harvest.report b w <;> simp <;> omega

theorem trigger {b : Bool} {w : Word} {i : Nat} (h : Harvest.report b w=some i) :
    First (Parcel.source b w) (Harvest.command (b::w) (i+1)) := by
  have g := Parcel.next b w
  rw [h] at g
  exact (Harvest.firstIssue (i:=i+1) g).2

theorem quiet {b : Bool} {w : Word} (h : Harvest.report b w=none) :
    Seam.Safe (Parcel.source b w) := by
  have g := Parcel.next b w
  rw [h] at g
  exact Harvest.never g

theorem criterion (b : Bool) (w : Word) :
    Halts CTS.next marked (Parcel.source b w) ↔ ∃i,Harvest.report b w=some i := by
  constructor
  · rintro ⟨j,f⟩
    cases g : Harvest.report b w
    · exact False.elim (Parcel.quiet g j f)
    exact ⟨_,rfl⟩
  rintro ⟨i,h⟩
  exact ⟨_,(trigger h).1⟩

end Rule30.ForwardLoom.Parcel
