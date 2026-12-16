import Rule30.CopperTwillFlip

/-! Every later display on the same edited trajectory reflects the alternate carried bit. -/
namespace Rule30.Copper.Twill
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Center.Reverse (word)
set_option Elab.async false

def marked (w : Script) (k : Nat) :=
  Skein.altered (board w .first) (tick k) (place w.length k+4)

theorem prior (u : Script) (w : Tape) (n : Nat) (h : (padded 0 u++w).length=count 0 n) :
    Skein.tip (padded 0 u++w).length w.length=place n u.length+4 := by
  rw [List.length_append,Weft.strip] at h
  rw [Skein.tip,List.length_append,Weft.strip]
  unfold atSite site coast place
  omega

theorem showEdited (u w v : Script) (f : Lens) (p : 0<u.length) (b q : Bool)
    (h : u.foldl applyTo .first=pin b) (g : w.foldl applyTo (pin (!b))=pin q) :
    let z := u++w++display f::v
    cell (marked z u.length) z.length (u++w).length=f q := by
  obtain ⟨r,e⟩ := lead u w p f
  let t := padded (Weft.next (count 0 (u++w).length)) v
  have y := raw (padded 0 u) r t (f true) b (by rw [Weft.effect];exact h)
  dsimp only at y ⊢
  have r := prior u (rest u w f++last (f true)::t) (u++w++display f::v).length (by
    rw [←List.append_assoc,frontPart]
    exact (congrArg List.length (parts (u++w) v f)).symm.trans (Weft.strip _))
  have s : (f true ^^ decide ((rest u w f).foldl act (pin (!b))=.third))=f q := by
    rw [rest,List.foldl_append,List.foldl_append,Weft.neutral,Weft.effect,g,truth]
  rw [←e,r,s,←List.append_assoc,frontPart,position,beforeSize,Weft.strip] at y
  rw [cell,marked,board,parts]
  exact y

end Rule30.Copper.Twill
