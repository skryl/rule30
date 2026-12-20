import Rule30.BobbinLogicTailPrimeSwitchProgram

/-!
After two clock ticks a 34-ray panel and the adjacent 14- and
20-ray panels have identical bits except for the eighth bit. The
two copies in a whole instruction have opposite polarities.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime.Switch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

def two : Trace := [cold,hot]
def rotated (t : Tile) := Repeat.manyBits two (bits t)

def load : List Tile → Tape → Tape
  | [],s => s
  | t::w,s => Rec.concat (rotated t).testBit (rays t) (load w s)

theorem shifted (w : List Tile) (s : Tape) :
    fillTrace two (tape w s)=load w (fillTrace two s) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    have h : ∀t, walk two (rotated t).testBit (rays t)=two := by decide +kernel
    have e := Repeat.packed two
      (Rec.concat (rotated t).testBit (rays t) (fillTrace two (tape w s)))
    rw [Race.Guard.Stable.unpack (h t),rotated,←Repeat.many_ok,Repeat.unpacked,Repeat.unpacked,
      ih,Repeat.many_ok] at e
    exact e

theorem load_append (u v : List Tile) (s : Tape) :
    load (u++v) s=load u (load v s) := by
  induction u with
  | nil => rfl
  | cons a w ih => rw [List.cons_append,load,ih,load]

theorem load_tail (w : List Tile) (s : Tape) : drop (load w s) (span w)=s := by
  induction w with
  | nil => funext i; simp [drop,load,span]
  | cons a w ih => rw [load,span,Rec.split,Rec.tail];exact ih

theorem load_early (w : List Tile) (s t : Tape) (i : Nat) (l : i<span w) :
    load w s i=load w t i := by
  induction w generalizing i with
  | nil => simp [span] at l
  | cons a w ih =>
    rw [load,load,Rec.concat,Rec.concat]
    split
    · rfl
    · rw [span] at l
      exact ih _ (by omega)

theorem load_late (w : List Tile) (s : Tape) (i : Nat) (l : span w≤i) :
    load w s i=s (i-span w) := by
  have h := congrFun (load_tail w s) (i-span w)
  rw [drop,show span w+(i-span w)=i by omega] at h
  exact h

theorem span_bit (b : Bool) : span (bit b)=34 := by cases b <;> rfl

def zero : Tape := fun _ => false

theorem single (b : Bool) (s : Tape) (i : Nat) (l : i<34) :
    load (bit b) s i=if i=7 then !b else load (bit false) zero i := by
  have e : ∀b, ∀i : Fin 34,load (bit b) zero i.val=
      if i.val=7 then !b else load (bit false) zero i.val := by decide +kernel
  rw [load_early (bit b) s zero i (by rw [span_bit];exact l)]
  exact e b ⟨i,l⟩

def before := switch true ++ X ++ switch true ++ front
def between := rear ++ X ++ Z ++ X ++ switch false ++ switch false ++ front
def after := rear ++ X

theorem shape (b : Bool) :
    block b=before++(bit (!b)++(between++(bit b++after))) := by
  simp only [block,program,List.flatMap_cons,List.flatMap_nil,word,before,between,after,
    switch,slots,List.append_nil,List.append_assoc]

theorem widths : span before=4794 ∧ span between=7366 ∧ span after=1244 := by
  have hx : span X=690 := rfl
  have hz : span Z=1328 := rfl
  simp only [before,between,after,span_append,hx,hz,span_front,span_rear,span_switch]
  decide

theorem pair (b : Bool) (s : Tape) (i : Nat) (l : i<13472) :
    load (block b) s i=if i=4801 then b else
      if i=12201 then !b else load (block false) zero i := by
  obtain ⟨x,y,z⟩ := widths
  simp only [shape,load_append]
  by_cases h : i<4794
  · rw [if_neg (by omega),if_neg (by omega)]
    exact load_early _ _ _ i (by omega)
  rw [load_late before _ i (by omega),load_late before _ i (by omega),x]
  by_cases g : i-4794<34
  · rw [single (!b) _ _ g,single (!false) _ _ g,Bool.not_not]
    by_cases a : i=4801
    · subst i; rfl
    · rw [if_neg a,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rw [load_late (bit _) _ _ (by rw [span_bit];omega),
    load_late (bit _) _ _ (by rw [span_bit];omega),span_bit,span_bit,if_neg (by omega)]
  by_cases r : i-4794-34<7366
  · rw [if_neg (by omega)]
    exact load_early _ _ _ _ (by omega)
  rw [load_late between _ _ (by omega),load_late between _ _ (by omega),y]
  by_cases q : i-4794-34-7366<34
  · rw [single b _ _ q,single false (load after zero) _ q]
    by_cases a : i=12201
    · subst i; rfl
    · rw [if_neg a,if_neg (by omega),if_neg (by omega)]
  rw [load_late (bit _) _ _ (by rw [span_bit];omega),
    load_late (bit _) _ _ (by rw [span_bit];omega),span_bit,span_bit,if_neg (by omega)]
  exact load_early _ _ _ _ (by omega)

end Field.Pair.Prime.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
