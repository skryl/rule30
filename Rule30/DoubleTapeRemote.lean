import Rule30.TwoFiveVelocity
import Rule30.DoubleTapePentRewriteReportCode

/-! A stationary 64-cell word reads the first arrival of a westbound
Compass marker. Its first twelve bits determine the stock phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false

open Rule30.Plan.Packed (pack pack_bit)

def crest (i : Int) :=
  if i<0 then stock 0 i else Form.left.word.testBit i.toNat

def alarm : Detector :=
  ⟨-60,List.ofFn (fun i : Fin 64 => crest (-60+i.val)),by simp⟩

def Seen (x : Row) (j : Int) := ∀ i : Fin 64, x (j-60+i.val)=crest (-60+i.val)

variable {x y : Row} {j t₀ : Int} {t m : Nat}

theorem fires (x : Row) (j : Int) : alarm.fires (shift x j) ↔ Seen x j := by
  constructor
  · intro h i
    have a := h ⟨i.val,by simp [alarm]⟩
    simp only [alarm,List.get_eq_getElem,List.getElem_ofFn,shift] at a
    rwa [show (-60:Int)+↑i.val+j=j-60+↑i.val by omega] at a
  intro h i
  have l := i.isLt
  simp only [alarm,List.length_ofFn] at l
  simp only [alarm,List.get_eq_getElem,List.getElem_ofFn,shift]
  rw [show (-60:Int)+↑i.val+j=j-60+↑i.val by omega]
  exact h ⟨i.val,l⟩

private theorem unique (d : Fin 101) :
    (∀ i : Fin 12,bit (95+(-60+i.val)+d.val)=bit (95+(-60+i.val))) → d.val=0 :=
  by decide +revert +kernel

theorem Seen.sync {v : Int} (h : Seen x j)
    (a : ∀ k≤j-49, x k=bit (95+k+v)) : (j+v)%101=0 := by
  let d : Fin 101 := ⟨((j+v)%101).toNat,by omega⟩
  have z : (d.val : Int)=(j+v)%101 := by dsimp [d];omega
  have e : d.val=0 := by
    apply unique d
    intro i
    have u := h ⟨i.val,by omega⟩
    dsimp only at u
    rw [a _ (by omega),crest,if_pos (by omega),stock,Int.natCast_zero,Int.mul_zero,Int.add_zero,
      bit.same (j:=95+(-60+i.val)+d.val) (by omega)] at u
    exact u
  omega

theorem Seen.high (h : Seen x j) : x (j+3)=true := by
  have z := h ⟨63,by decide⟩
  rw [show j-60+↑(63:Nat)=j+3 by omega] at z
  exact z

theorem Seen.absent {v : Int} (h : Seen x j) (a : ∀ k≤j+3, x k=bit (95+k+v)) : False := by
  have e := h.sync (v:=v) (fun k l => a _ (by omega))
  have z := h.high
  rw [a _ (by omega),bit.same (j:=98) (by omega)] at z
  exact absurd z (by decide)

theorem get (h : Lane .left y t j) (b : t₀<25) :
    y (j+t₀)=crest t₀ := by
  unfold crest
  split
  · rw [h.early _ (by omega),stock,stock]
    have v := h.1
    change (95+j+11*t)%101=95 at v
    apply bit.same
    omega
  have r := h.2.1.1 t₀.toNat (by change _<25;omega)
  rwa [Int.toNat_of_nonneg (by omega : 0≤t₀)] at r

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote
