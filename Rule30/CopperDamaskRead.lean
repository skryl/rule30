import Rule30.CopperTwillResult

/-! Arbitrary ternary register states can enter the Twill aperture. Here the three cases allow one live carry to gate a second, recomputed parity. -/
namespace Rule30.Copper.Damask
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Twill (delta Lens display restore early last running cell gate acc)
set_option Elab.async false

def check (f : Lens) (s : State) :=
  f true ^^ decide ((early f).foldl act s=.third)

theorem actual (u v : Script) (f : Lens) :
    let w := u++display f::v
    cell (run (board w .first)) w.length u.length=check f (u.foldl applyTo .first) := by
  have p := Twill.observeRaw (Twill.before u f) (padded (Weft.next (count 0 u.length)) v)
    (f true)
  dsimp only at p ⊢
  rw [Twill.position,Twill.beforeSize] at p
  rw [cell,board,Twill.parts]
  refine p.trans ?_
  rw [Twill.before,List.foldl_append,List.foldl_append,Weft.neutral,Weft.effect];rfl

theorem edited (u w v : Script) (f : Lens) (p : 0<u.length) (b : Bool)
    (h : u.foldl applyTo .first=pin b) :
    let z := u++w++display f::v
    cell (Twill.marked z u.length) z.length (u++w).length=
      check f (w.foldl applyTo (pin (!b))) := by
  obtain ⟨r,e⟩ := Twill.lead u w p f
  let t := padded (Weft.next (count 0 (u++w).length)) v
  have y := Twill.raw (padded 0 u) r t (f true) b (by rw [Weft.effect];exact h)
  dsimp only at y ⊢
  have r := Twill.prior u (Twill.rest u w f++last (f true)::t)
    (u++w++display f::v).length (by
    rw [←List.append_assoc,Twill.frontPart]
    exact (congrArg List.length (Twill.parts (u++w) v f)).symm.trans (Weft.strip _))
  rw [←e,r,←List.append_assoc,Twill.frontPart,Twill.position,Twill.beforeSize,Weft.strip] at y
  rw [cell,Twill.marked,board,Twill.parts]
  refine y.trans ?_
  rw [Twill.rest,List.foldl_append,List.foldl_append,Weft.neutral,Weft.effect];rfl

theorem both (u w v : Script) (f : Lens) (p : 0<u.length) (b e : Bool)
    (h : u.foldl applyTo .first=pin b) :
    let z := u++w++display f::v
    cell (running z u.length e) z.length (u++w).length=
      check f (w.foldl applyTo (pin (b ^^ e))) := by
  cases e
  · rw [Bool.xor_false]
    have q := actual (u++w) v f
    dsimp only at q
    rw [List.foldl_append,h] at q
    exact q
  rw [Bool.xor_true]
  exact edited _ _ _ _ p b h

end Rule30.Copper.Damask
