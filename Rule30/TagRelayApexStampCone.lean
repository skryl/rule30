import Rule30.TagRelayApexBeaconLongFrame
import Rule30.TagRelayApexSupport

/-! At the visit itself, the entire western launch suffix is already common to every phase and every receiver of sufficient range. A finite suffix plus the initial phase word forces all required future sensor samples. -/
namespace Rule30.TagRelay.Apex.Stamp
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Beacon Beacon.Long
set_option Elab.async false

open Fixed (tone)

def template : Row := fun j =>
  if j<0 then load west j else (code 5).testBit j.toNat

/-- Read the constant western prefix and phase five's exact 29 cells. -/
def marker (L : Nat) : Detector where
  start := -(L:Int)
  pattern := List.ofFn fun k : Fin (L+29) => template (-(L:Int)+k)
  nonempty := by
    intro e
    have q := congrArg List.length e
    rw [List.length_ofFn,List.length_nil] at q
    omega

variable {x y : Row} {n L t m : Nat} {r : Receiver}

theorem fires (L : Nat) (x : Row) :
    (marker L).fires x ↔ ∀j : Int,-(L:Int)≤j → j<29 → x j=template j := by
  simp only [Detector.fires,marker,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h j a b
    have q := h ⟨(j+L).toNat,by rw [List.length_ofFn];omega⟩
    change x (-(L:Int)+↑(j+↑L).toNat)=template (-(L:Int)+↑(j+↑L).toNat) at q
    rwa [show -(L:Int)+↑(j+↑L).toNat=j by omega] at q
  intro h i
  have q := i.isLt
  simp only [List.length_ofFn] at q
  exact h _ (by omega) (by omega)

theorem westward (r : Receiver) (n : Nat) (y : Row) (j : Int)
    (l : -3045-9*↑n≤j) (h : j<0) : route r n y j=template j := by
  rw [route,template,if_pos h]
  apply load_same h
  intro u a _
  rw [Receiver.arm,if_neg (by change ¬u< -1736-9*(n:Int)-2;omega)]

theorem present (g : Ready x (route r n y) 5) (l : L≤3045+9*n) :
    (marker L).fires x := by
  rw [fires]
  intro j a b
  by_cases e : j<0
  · rw [g.base _ e,westward _ _ _ _ (by omega) e]
  rw [template,if_neg e]
  have q := g.word j.toNat (by change j.toNat<29;omega)
  rw [show (0:Int)+↑j.toNat=j by omega] at q
  exact q.symm

/-- The observed row may have any material outside the strip. Complete
its western side to a routed launch, keeping the actual eastern side. -/
theorem forces (g : (marker L).fires x) (l : t+884≤L) :
    run x t sensor=tone 5 t := by
  let z : Row := fun j => if j<0 then route reader (L+148) west j else x j
  have a := (fires L x).mp g
  have b : Ready z (route reader (L+148) west) 5 := by
    refine ⟨fun _ e => if_pos e,?_⟩
    intro j h
    change j<29 at h
    unfold z
    rw [if_neg (by omega),a _ (by omega) (by omega),template,if_neg (by omega)]
    simp
  rw [←hears b (by omega) (t:=t) (by omega)]
  apply light_cone
  intro j u _
  unfold z
  split
  · rename_i e
    unfold sensor at u
    rw [a _ (by omega) (by omega),westward _ _ _ _ (by omega) e]
  rfl

def aperture (m : Nat) := 2992+Long.length m

theorem dense (g : (marker (aperture m)).fires (run x t)) :
    Long.test m true x (t+2109) := by
  intro j h _
  rw [Nat.add_assoc,run_add]
  exact forces g (by unfold aperture;omega)

end Rule30.TagRelay.Apex.Stamp
