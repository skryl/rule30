import Rule30.ForwardLoomRatioTrace

/-! At the strobe the entire raw parser is characterized,
with no address restriction. -/
namespace Rule30.SparseTag.Ratio
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock shape)
open ForwardLoom.Scale (detector)

variable (n : Nat) (b : Bool)

theorem miss (j : Nat) (s : Bool) (v : Bits) :
    let c := clock n false
    c.parse (c.row (age n)) j (s::v)=false := by
  have h : raw n false≠raw n true := by
    intro e
    have x := (source n true).mpr rfl
    rw [←e] at x
    exact Bool.false_ne_true ((source n false).mp x)
  exact Strike.mismatched (c:=clock n false)
    (x:=Depth.line (2*(n+1)) (2*(n+1)) false)
    (y:=Depth.line (3*(n+1)) (n+1) false)
    ((length n false).trans (length n true).symm) h rfl (arrival n)
    (Nat.le_trans (Nat.le_of_eq (length n false)) (lower n).1) j s v

theorem hit (j : Nat) (v : Bits) :
    let c := clock n true
    c.parse (c.row (age n)) j v=true ↔ j=address n ∧ v=payload n :=
  (clock n true).parsed (n:=age n) (arrival n) j v

theorem matched :
    let c := clock n b
    c.Mark program.size 3 (c.row (age n)) ↔ b=true := by
  cases b
  · constructor
    · rintro ⟨j,v,_,g⟩
      exact False.elim (Bool.false_ne_true ((miss n j true v).symm.trans g))
    intro h;cases h
  apply iff_of_true _ rfl
  have g := (Focus.Path.reaches (p:=program) (path n).live).1
  refine ⟨address n,[false,false,false]++stream (Depth.arm ((3*half n+1)/2) false++
    Depth.group ((half n+1)/2)),congrArg Fin.val (g.symm.trans (marked n).1),?_⟩
  exact (hit n _ _).mpr ⟨rfl,rfl⟩

theorem observer :
    let c := clock n b
    detector.eventually c.x ↔ ∃ j,c.RawReport (shape program) 3 j 0 := by
  exact (trace n b).sound.trans ((clock n b).rawObserver (p:=target) (w:=raw n b) (loaded n b) rfl)

end Rule30.SparseTag.Ratio
