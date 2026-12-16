import Rule30.CopperSpindleBoard

/-! Exhaustion on every Spindle Track input iff a stationary two-sample Rule 30 detector fires. Editing one live phase bit reverses the entire verdict. -/
namespace Rule30.Copper.Spindle
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (machine)
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date Script)
open Skein (pin report first altered)
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → switchBit
set_option Elab.async false

def result (r : Nat → Row) (n : Nat) (p : Prop) :=
  (report r ↔ p) ∧ (p → first r (date (n+1)+15)) ∧ (¬p → ¬report r)

theorem correct {r : Nat → Row} {n : Nat} {p q : Prop} (h : q ↔ p)
    (d : (q → first r (date (n+1)+15)) ∧ (¬q → ¬report r)) :
    result r n p := by
  rw [←h]
  exact ⟨⟨fun a => Classical.byContradiction fun e => d.2 e a,fun a => ⟨_,(d.1 a).1⟩⟩,d⟩

theorem ordinary (w : Word) : result (live w) w.length (stops w) := by
  have d := Weft.vertical (program w) .first
  rw [total] at d
  rw [live,masks,start]
  apply correct (q:=(program w).foldl applyTo .first=.first) _ d
  rw [verdict]
  have g := done w true
  change (program w).foldl applyTo .first=.first ↔ _ at g
  rw [g];cases active w <;> decide

theorem diagnostic (u v : Word) (p : 0<u.length) :
    result (changed (u++v) u.length) (u++v).length (¬stops (u++v)) := by
  obtain ⟨f,r,e⟩ : ∃f r,program v=f::r := by
    cases v with
    | nil => exact ⟨drive true,[],rfl⟩
    | cons b v => exact ⟨drive b,program v,rfl⟩
  have h := Skein.arm (script u) (by rw [steps];omega) f r _ (boundary u)
  dsimp only [Skein.demo] at h
  rw [←e,span,steps] at h
  rw [changed,site,masks,start,join]
  apply correct (q:=(program v).foldl applyTo (pin (!active u))=.first) _ h
  rw [done,verdict,parity]
  cases active u <;> cases active v <;> decide

theorem interrupt (w : Word) (p : 0<w.length) :
    let a := sample (live w) w.length w.length
    let y := changed w w.length
    read w=some a ∧ sample y w.length w.length=(!a) ∧
    sample (live w) w.length (w.length+1)=(!a) ∧
    sample y w.length (w.length+1)=a ∧
    result (live w) w.length (stops w) ∧ result y w.length (¬stops w) := by
  have d := diagnostic w [] p
  have e := opposite w []
  have g := peek w []
  rw [List.append_nil] at d e g
  dsimp only
  rw [g]
  exact ⟨wire w,e,closing w,inversion w p,ordinary w,d⟩

end Rule30.Copper.Spindle
