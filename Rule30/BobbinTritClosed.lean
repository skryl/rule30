import Rule30.BobbinTritOne
import Rule30.BobbinTritGateMuted

/-! Both growing gate pages and every later descendant are within
the four-block classification. A sweep beginning at phase four
cannot generate a cursor shift while it stays in this alphabet. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Alphabet
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase)
set_option Elab.async false

def Coded (v : Word) := ∃w,v=enc w

theorem join {u v : Word} (a : Coded u) (b : Coded v) : Coded (u++v) := by
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,rfl⟩ := b
  exact ⟨x++y,List.flatMap_append.symm⟩

theorem codeY (n : Nat) : Coded (copies Y n) := by
  induction n with
  | zero => exact ⟨[],rfl⟩
  | succ n ih => exact join (u:=Y) ⟨[3],rfl⟩ ih

theorem letter (d : Digit) : Coded (glyph d) := by
  refine ⟨[⟨d.val,by omega⟩],?_⟩
  decide +revert

theorem remains (v : Page) (n : Nat) : Coded (image v n) := by
  induction v with
  | nil => exact ⟨[],rfl⟩
  | cons a v ih =>
    rw [image,List.flatMap_cons,←image]
    apply join _ ih
    unfold trace
    split
    · exact ⟨[3],rfl⟩
    exact join (codeY _) (join (codeY _) (letter _))

theorem coded (v : Tape) (n : Nat) : Coded (layer v n) := by
  induction v with
  | nil => exact ⟨[],rfl⟩
  | cons d v ih =>
    rw [layerCons,slot,tail]
    exact join (join (codeY _) (join (codeY _) (join (letter _) (codeY 2)))) ih

theorem codedOff (a b : Bool) (v : Tape) (m n : Nat) : Coded (Gate.muted a b v m n) :=
  join (coded _ _) (join (codeY _) (coded _ _))

theorem strict {x y : Word} {t s i : Nat}
    (a : phase t=4) (b : phase s=4)
    (p : Coded (line source x t)) (q : Coded (line source y s))
    (g : (line source x t)[i]?=some true) (h : (line source x t).set i false=line source y s) :
    ∃u v,In x t u ∧ In y s v ∧
      ∀n,(line source y (start s v (n+1))).length+5*(n/3+1)=
        (line source x (start t u (n+1))).length := by
  obtain ⟨u,e⟩ := p
  obtain ⟨v,f⟩ := q
  have c : In x t u := ⟨a,e⟩
  have d : In y s v := ⟨b,f⟩
  exact ⟨u,v,c,d,fun n => (permanent c d g h n).symm⟩

end Rule30.ForwardLoom.Bobbin.Trit.Alphabet
