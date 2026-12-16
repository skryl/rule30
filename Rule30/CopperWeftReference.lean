import Rule30.CopperWeftResult
import Rule30.CompassQueueFlareColumn

/-! The inverse western preparation may already contain a vertical double zero. Two zeros twelve ticks apart are absent throughout that preparation and the later quiet clock. -/
namespace Rule30.Copper.Weft
open ForwardLoom.Switch
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
set_option Elab.async false

open ForwardLoom.Toggle (west plain ray)
open Rotor.Front.Pair.Compass.Queue.Flare.Column (uninterrupted)

def ref (t : Int) : Bool := if 0≤t ∨ t< -5 then bit (118+39*t) else west (-t).toNat 2

theorem approach (d : Nat) : west d 2=ref (-↑d) := by
  rw [ref]
  split
  · by_cases b : d=0
    · subst d;decide
    rw [ForwardLoom.Toggle.common _ _ (by unfold ray;omega),plain]
    exact same (by omega)
  rw [show (- -(↑d : Int)).toNat=d by omega]

theorem departure (t : Nat) : ref (↑t)=bit (118+39*↑t) := by
  rw [ref,if_pos (by omega)]

theorem adjacent (t : Int) : bit (118+39*t)=true ∨ bit (118+39*(t+1))=true := by
  have v := uninterrupted (z:=116+39*t) (by omega)
  unfold Rotor.Front.Pair.Compass.Queue.Flare.Column.idle at v
  rw [same (j:=118+39*t) (by omega),same (i:=116+39*t+39+2) (j:=118+39*(t+1)) (by omega)] at v
  exact v

private theorem seam : ∀i : Fin 17,
    let t : Int := ↑i.val-17
    ref t=true ∨ ref (t+12)=true := by decide +kernel

theorem separated (t : Int) : ref t=true ∨ ref (t+12)=true := by
  by_cases h : -17≤t ∧ t<0
  · have p := seam ⟨(t+17).toNat,by omega⟩
    dsimp only at p
    rw [show (↑(t+17).toNat:Int)-17=t by omega] at p
    exact p
  rw [ref,ref,if_pos (by omega),if_pos (by omega),same (i:=118+39*(t+12))
    (j:=118+39*(t+1)) (by omega)]
  exact adjacent t

end Rule30.Copper.Weft
