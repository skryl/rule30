import Rule30.ForwardLoomMirror
import Rule30.SparseTagSpace
import Rule30.SparseTagDirect

/-! Ordered pairs of separate copies. No equality, xor or weight
is evaluated by the constructor. Padding has normalized weight one. -/
namespace Rule30.ForwardLoom.Mirror
open SparseTag (Bits Records)
open SparseTag (Reaches)

def matrix (x : Bits) := x.flatMap fun a => x.map fun b => Test.mk a b b
def work (rs : Records) := rs.flatMap matrix
def filler : Test := ⟨false,false,true⟩

def space (n : Nat) := (4*n+1)*(4*n+1)

def tasks (w : Bits) :=
  let vs := work (SparseTag.questions w)
  vs ++ List.replicate (space w.length-vs.length) filler

def masks (u v : Bits) := matrix (u++v.map (!·))

theorem count_add (u v : List Test) : count (u++v)=count u + count v := by
  induction u <;> simp_all [count,Nat.add_assoc]

private theorem mirror_line (a : Bool) (xs : Bits) :
    count (xs.map fun b => Test.mk a b b)+2*(xs.map fun b => a ^^ b).count true=
      2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.count_cons,List.length_cons,
      show ∀ (v : Test) vs, count (v::vs)=hits v+count vs by simp [count]]
    cases a <;> cases x <;> simp [hits] at * <;> omega

private theorem rectangle (u v : Bits) :
    let rs := u.flatMap fun a => v.map fun b => Test.mk a b b
    let s := HiddenTile.Balance.pairs u v
    rs.length=s.length ∧ count rs+2*s.count true=2*s.length := by
  dsimp only [HiddenTile.Balance.pairs]
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons a u ih =>
    have h := mirror_line a v
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,
      List.count_append,count_add,List.length_map,List.length_map]
    omega

theorem matrix_eval (x : Bits) :
    (matrix x).length=x.length*x.length ∧
    (matrix x).length≤count (matrix x) ∧
    ((matrix x).length<count (matrix x) ↔ SparseTag.value x≠0) := by
  have e := rectangle x x
  have f := SparseTag.bound x
  have g := SparseTag.strict x
  rw [← g]
  unfold matrix SparseTag.square at *
  have h := HiddenTile.Balance.pairSize x x
  dsimp only at e
  omega

theorem totals (rs : Records) :
    (work rs).length=(SparseTag.tables rs).length ∧
    count (work rs)+2*(SparseTag.tables rs).count true=2*(SparseTag.tables rs).length := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x rs ih =>
    have e : (matrix x).length=(SparseTag.square x).length ∧
        count (matrix x)+2*(SparseTag.square x).count true=2*(SparseTag.square x).length :=
      rectangle x x
    rw [show work (x::rs)=matrix x++work rs from rfl,
      show SparseTag.tables (x::rs)=SparseTag.square x++SparseTag.tables rs from rfl,
      List.length_append,List.length_append,count_add,List.count_append]
    omega

theorem pad_count (n : Nat) : count (List.replicate n filler)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,show ∀ v vs, count (v::vs)=hits v+count vs by simp [count],
      show hits filler=1 from rfl,ih]
    omega

theorem all (w : Bits) :
    (tasks w).length=space w.length ∧
    (tasks w).length≤count (tasks w) ∧
    ((tasks w).length<count (tasks w) ↔ Reaches (CTS.initial SparseTag.program w)) := by
  have e := totals (SparseTag.questions w)
  have f := SparseTag.limit (SparseTag.questions w)
  have g := SparseTag.Preview.dataSize w
  rw [SparseTag.answer]
  dsimp only [tasks]
  rw [List.length_append,List.length_replicate,count_add,pad_count]
  unfold SparseTag.data at g ⊢
  unfold space
  omega

theorem two (u v : Bits) (h : u.length=v.length) :
    (masks u v).length=(2*u.length)*(2*u.length) ∧
    (masks u v).length≤count (masks u v) ∧
    ((masks u v).length<count (masks u v) ↔
      Reaches (CTS.initial SparseTag.program (SparseTag.pair u v))) := by
  have f := matrix_eval (u++v.map (!·))
  have d := SparseTag.counts u
  have e := SparseTag.counts v
  rw [show (u++v.map (!·)).length=2*u.length by
    rw [List.length_append,List.length_map]; omega] at f
  refine ⟨f.1,f.2.1,f.2.2.trans ?_⟩
  rw [SparseTag.add,SparseTag.neg,SparseTag.weights,SparseTag.value,SparseTag.value]
  omega

end Rule30.ForwardLoom.Mirror
