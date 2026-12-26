import Rule30.SuccinctComplexGate
import Rule30.SuccinctBalanceCheckSubstitute

/-!
Two compact binary sheets for every physical site. The data sheet
supplies the background, header, data pins and final zero command.
The enable sheet supplies only four pins per record. They have no
coincident high cells. Each input tree is transformed independently.
-/
namespace Rule30.Succinct.Complex
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Charge.Check.Compact (substitute reverse names flatSize)
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
set_option Elab.async false

namespace Sheet

/-- Physical fields in order of increasing distance west. -/
def base (d : Bool) := List.ofFn fun i : Fin 36 => d && Finger.board [] (-↑i.val)
def field (d b : Bool) := List.ofFn fun i : Fin 9586 =>
  if i.val=6555 then b else d && Switch.load (Finger.block false) Switch.zero i.val
def tile (d b : Bool) := (fields (d && b) (!d && b)).flatMap (field d)

def sheet (d : Bool) (w : Word) : Word :=
  .join (.lit (field d false).reverse)
    (.join (substitute (tile d) w) (.lit (base d).reverse))

theorem base_size (d : Bool) : (base d).length=36 := List.length_ofFn

theorem field_size (d b : Bool) : (field d b).length=9586 := List.length_ofFn

theorem tile_size (d b : Bool) : (tile d b).length=95860 := by
  rw [tile,flatSize _ _ (field_size d)]
  rfl

theorem print (d : Bool) (w : Word) :
    (sheet d w).expand=
      (base d ++ w.expand.flatMap (tile d) ++ field d false).reverse := by
  rw [sheet,Word.expand,Word.expand,Word.expand,Word.expand,reverse,
    List.reverse_append,List.reverse_append]

def span (n : Nat) := 36+95860*n+9586

theorem width (d : Bool) (w : Word) : (sheet d w).width=span w.width := by
  rw [←Word.length,print,List.length_reverse,List.length_append,List.length_append,
    base_size,field_size,flatSize _ _ (tile_size d),Word.length]
  rfl

theorem subcost (d : Bool) (w : Word) :
    (substitute (tile d) w).code.length≤287580*w.code.length := by
  induction w with
  | lit v =>
    have g := names (v.flatMap (tile d)).reverse
    rw [List.length_reverse,flatSize _ _ (tile_size d)] at g
    rw [substitute]
    conv => rhs; rw [Word.code,List.length_cons,List.length_cons,List.length_append]
    omega
  | join u v a b =>
    simp only [substitute,Word.code,List.length_cons,List.length_append]
    omega
  | copies n v h =>
    simp only [substitute,Word.code,List.length_cons,List.length_append]
    omega

theorem cost (d : Bool) (w : Word) :
    (sheet d w).code.length≤287580*w.code.length+9680 := by
  have h := subcost d w
  have a : (36:Nat).log2<6 := (Nat.log2_lt (by decide)).mpr (by decide)
  have b : (9586:Nat).log2<14 := (Nat.log2_lt (by decide)).mpr (by decide)
  simp only [sheet,Word.code,List.length_cons,List.length_append,List.length_reverse,
    base_size,field_size,number_length]
  omega

variable (f : Bool → Bool → Bool) (left : ∀x,f x false=x) (right : ∀x,f false x=x)
include left right

omit right in
theorem mergeBase : List.zipWith f (base true) (base false)=base true := by
  apply List.ext_getElem
  · rw [List.length_zipWith,base_size,base_size];rfl
  intro i a b
  simp only [List.getElem_zipWith,base,List.getElem_ofFn,Bool.false_and,left]

theorem mergeField (a b : Bool) (l : a=false ∨ b=false) :
    List.zipWith f (field true a) (field false b)=field true (a || b) := by
  apply List.ext_getElem
  · rw [List.length_zipWith,field_size,field_size,Nat.min_self,field_size]
  intro i s t
  simp only [List.getElem_zipWith,field,List.getElem_ofFn,Bool.false_and]
  split
  · rcases l with rfl|rfl <;> simp only [left,right,Bool.false_or,Bool.or_false]
  exact left _

omit left right in
theorem zipField (a b : Bool) (u v : List Bool) :
    List.zipWith f (field true a ++ u) (field false b ++ v)=
      List.zipWith f (field true a) (field false b) ++ List.zipWith f u v :=
  List.zipWith_append ((field_size _ _).trans (field_size _ _).symm)

theorem mergeTile (b s : Bool) :
    List.zipWith f (tile true b) (tile false s)=(fields b s).flatMap (field true) := by
  simp only [tile,fields,List.flatMap_cons,List.flatMap_nil,Bool.not_true,Bool.not_false,
    Bool.true_and,Bool.false_and,zipField]
  simp only [mergeField f left right false s (Or.inl rfl),mergeField f left right false false (Or.inl rfl),
    mergeField f left right b false (Or.inr rfl),
    Bool.false_or,Bool.or_false,List.zipWith_nil_left]

theorem mergeTiles (u v : List Bool) :
    List.zipWith f (u.flatMap (tile true)) (v.flatMap (tile false))=
      (commands (u.zip v)).flatMap (field true) := by
  induction u generalizing v with
  | nil => rfl
  | cons b u ih =>
    cases v with
    | nil => simp [commands]
    | cons s v =>
      rw [List.flatMap_cons,List.flatMap_cons,List.zipWith_append (show
        (tile true b).length=(tile false s).length from
          (tile_size _ _).trans (tile_size _ _).symm),mergeTile f left right,ih,
        List.zip_cons_cons]
      simp only [commands,List.flatMap_cons,List.flatMap_append]

def tape (v : List Bool) := base true ++ v.flatMap (field true)

theorem merge (u v : Word) (h : u.width=v.width) :
    List.zipWith f (sheet true u).expand (sheet false v).expand=
      (tape (commands (u.expand.zip v.expand) ++ [false])).reverse := by
  have e : (base true ++ u.expand.flatMap (tile true)).length=
      (base false ++ v.expand.flatMap (tile false)).length := by
    rw [List.length_append,List.length_append,base_size,base_size,flatSize _ _ (tile_size true),
      flatSize _ _ (tile_size false),Word.length,Word.length,h]
  rw [print,print,←List.reverse_zipWith (by rw [List.length_append,e,List.length_append (as:=_) (bs:=field false false),
    field_size,field_size]),List.zipWith_append e,List.zipWith_append (by rw [base_size,base_size]),
    mergeBase f left,mergeTiles f left right,mergeField f left right _ _ (Or.inl rfl),
    tape,List.flatMap_append,List.flatMap_singleton,List.append_assoc]
  rfl

omit left right in
theorem disjoint (u v : Word) (h : u.width=v.width) :
    List.zipWith (· || ·) (sheet true u).expand (sheet false v).expand=
      List.zipWith (· ^^ ·) (sheet true u).expand (sheet false v).expand := by
  rw [merge _ (by decide) (by decide) _ _ h,merge _ (by decide) (by decide) _ _ h]

end Sheet
end Rule30.Succinct.Complex
