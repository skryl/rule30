import Rule30.ForwardLoomParcelQueue

/-! A separate one-packet source uses the high input encoding.
Here the packet at tick 76 is the first generated 0001. The tag
queue contains only that packet after all older pairs pass. -/
namespace Rule30.ForwardLoom.Parcel
open Seam Cycle

def single (k : Nat) := Harvest.source (Parcel.tape k)
def singleInput (k : Nat) := Parcel.input true (Parcel.tape k)
def ageAt (k j : Nat) := 8*k+14+2*j

theorem crossed (j : Nat) : Harvest.Visits (blanks j) (!(odd j)) 0 := by
  induction j with
  | zero => exact .nil
  | succ j ih =>
    rw [blanks,List.replicate_succ',stepOdd]
    exact ih.snoc (b:=false) rfl

theorem zeros (j : Nat) : Harvest.records (blanks j)=List.replicate (2*j) false := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [blanks,List.replicate_succ,Harvest.records,Nat.mul_succ,
      List.replicate_succ,List.replicate_succ]
    exact congrArg (fun w => false::false::w) ih

theorem separate {k j : Nat} (l : j≤2*k) :
    Parcel.tape k=blanks j++blanks (2*k-j) := by
  have add (a b : Nat) :
      List.replicate (a+b) false=List.replicate a false++List.replicate b false := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
  rw [Parcel.tape,blanks,blanks,blanks,←add,show j+(2*k-j)=2*k by omega]

theorem pending {k j : Nat} (l : j≤2*k) :
    let X := singleInput k
    let s := single k
    (Seam.after s (ageAt k j)).tape=
      List.replicate (2*(2*k-j)) false++returned (run X 76) := by
  have t := (crossed j).path (blanks (2*k-j))
  rw [←separate l,zeros] at t
  have a : Harvest.readTime (Parcel.tape k) (blanks j) 0=ageAt k j := by
    rw [Harvest.readTime,Harvest.age,Harvest.steps,size,Harvest.cost,blanks,List.length_replicate,
      ageAt];omega
  rw [a] at t
  dsimp only
  rw [single,t.same,singleInput,actual,pile,List.append_nil];rfl

theorem singleIssue (k : Nat) :
    let X := singleInput k
    let s := single k
    let P := returned (run X 76)
    let Y := run X (time k)
    P=issued (Seam.after s (8*k+11)) ∧
    (Seam.after s (12*k+14)).tape=P ∧
    P=loop ∧ returned (run Y 14)=P ∧ east (run Y 22)=P ∧
    First s (12*k+17) ∧
    flag (run Y 26)=issued (Seam.after s (12*k+17)) ∧
    firstGap X (time k+26) := by
  have a := Harvest.initialIssue (Parcel.tape k)
  rw [Harvest.steps,size,show 4*(2*k+2)+3=8*k+11 by omega] at a
  have h : Harvest.Visits (Parcel.tape k) true 0 := Parcel.extend .nil k
  have e := h.mark
  have t : Harvest.readTime (Parcel.tape k) (Parcel.tape k) 0+3=12*k+17 := by
    rw [Harvest.readTime,Harvest.age,Harvest.steps,size,Harvest.cost,size];omega
  rw [t] at e
  have g := pending (k:=k) (j:=2*k) (by omega)
  dsimp only at g
  rw [ageAt,show 8*k+14+2*(2*k)=12*k+14 by omega,Nat.sub_self,
      Nat.mul_zero,List.replicate_zero,List.nil_append] at g
  obtain ⟨p,x,y,d,_,_⟩ := signal k
  exact ⟨p.trans a.symm,g,p,x,y,e,d.trans e.1.symm,(diagnostics k).2.2.2.1⟩

theorem causal (k : Nat) :
    let X := singleInput k
    let Y := run X (time k)
    let U := Recall.reverseAt (run X 76) 2
    let V := run U (86+108*k)
    returned U=Harvest.zeroes ∧
    run Y 22 4=true ∧ run V 22 4=false ∧
    Cycle.Safe U ∧ Cycle.Safe (Harvest.early Y) ∧ Cycle.Safe (Harvest.lateEdit Y) := by
  have v := (signal k).2.2.2.2.2
  have g := (readBack true true k).2.2.1
  rw [←editWrite] at g
  have f := (signal k).2.2.1
  rw [(signal k).1] at f
  simp only [east,loop,List.cons.injEq,and_true] at f
  exact ⟨revised true _,f.2.2.2,g,(diagnostics k).2.1,v.safeFirst.intact,v.safeSecond.intact⟩

end Rule30.ForwardLoom.Parcel
