import Rule30.ForwardLoomParcelReturn

/-! In the two-choice source both controls are productive.
The optional packet affects the read phase of the older packet.
Its phase contribution reaches the head through all the blanks. -/
namespace Rule30.ForwardLoom.Parcel
open Seam Cycle

theorem size (k : Nat) : (Parcel.tape k).length=2*k := by simp [Parcel.tape,blanks]

theorem longer (k : Nat) : Parcel.tape (k+1)=Parcel.tape k++[false]++[false] := by
  rw [Parcel.tape,Parcel.tape,blanks,blanks,Nat.mul_succ,List.replicate_succ',
    List.replicate_succ' (n:=2*k)]

theorem extend {u : Word} {q : Bool} {n : Nat} (h : Harvest.Visits u q n) (k : Nat) :
    Harvest.Visits (u++Parcel.tape k) q n := by
  induction k with
  | zero => simpa only [Parcel.tape,Nat.mul_zero,blanks,List.replicate_zero,List.append_nil]
  | succ k ih =>
    rw [longer,←List.append_assoc,←List.append_assoc]
    have t := (ih.snoc (b:=false) (by rfl)).snoc (b:=false) (by rfl)
    simpa only [turn,Bool.false_eq_true,if_false,Bool.not_not,Bool.toNat_false,Nat.add_zero] using t

theorem visits (b : Bool) (k : Nat) :
    Harvest.Visits (b::Parcel.tape k) b b.toNat := by
  have g := Parcel.extend (Parcel.entered b) k
  rw [List.singleton_append] at g
  exact g

theorem both (k : Nat) :
    let w := Parcel.tape k
    First (Parcel.source true w) (12*k+25) ∧
    Seam.Safe (Parcel.source false w) ∧
    (∀j,issued (Seam.after (Parcel.source false w) (12*k+20+4*j+3))=loop) := by
  have a := (visits true k).mark
  have d (b : Bool) :
      Harvest.readTime (b::Parcel.tape k) (b::Parcel.tape k) b.toNat=12*k+20+2*b.toNat := by
    rw [Harvest.readTime,Harvest.cost,Harvest.age,Harvest.steps,List.length_cons,size];omega
  rw [d,Bool.toNat_true,show 12*k+20+2*1+3=12*k+25 by omega] at a
  have g := visits false k
  refine ⟨a,Harvest.never g.inactive,fun j => ?_⟩
  have h := (g.continueAt j).2
  rw [d,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at h
  exact h

end Rule30.ForwardLoom.Parcel
