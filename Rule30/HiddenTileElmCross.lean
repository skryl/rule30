import Rule30.HiddenTileElmSlab

/-! The exact western edge of the leftward marker. -/
namespace Rule30.HiddenTile.Elm.Slab
open Rotor.Front.Pair
open Rotor.Front
open Rotor.Front.Pair.Compass (Lane bit)
open Fir (view)
open Ruler (frame)

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

variable {x : Row} {a i : Int} {t u k : Nat}

theorem clear (g : Lane .left x t a) (l : u<41) (e : i≤a-6) :
    ¬detector.fires (view (run x u) i) := by
  by_cases h : i=a-6 ∧ u=40
  · obtain ⟨rfl,rfl⟩ := h
    intro z
    have b := pattern.mp z ⟨0,by decide⟩
    dsimp only at b
    rw [view,Int.natCast_zero,Int.add_zero,quiet g (by omega) (by omega),
      show (95:Int)+(a-6-a)+10*↑(40:Nat)=489 by omega] at b
    contradiction
  apply silent (p:=95+(i-a)+10*↑u)
  intro j
  rw [view,quiet g l (by omega)]
  exact bit.same (by omega)

theorem approaching (g : Lane .left x t a) (l : u≤23) :
    run x u a≠bit (95+10*↑u) ↔ u=23 := by
  have b := exposed g u (47-u) (by omega)
  rw [frame,show a-47+↑(47-u:Nat)+↑u=a by omega] at b
  rw [b]
  exact (by decide +kernel : ∀v : Fin 24,
    (evolve 12276929368457721174388 v.val).testBit (47-v.val)≠bit (95+10*↑v.val) ↔ v.val=23) ⟨u,by omega⟩

theorem enters (g : Lane .left x t a) (l : u≤1) :
    detector.fires (view (run x u) a) ↔ u=1 := by
  constructor
  · intro z
    apply Classical.byContradiction
    intro h
    obtain rfl : u=0 := by omega
    have b := pattern.mp z ⟨0,by decide⟩
    have c := exposed g 0 47 (by omega)
    dsimp only at b
    rw [frame,show a-47+↑(47:Nat)+↑(0:Nat)=a by omega] at c
    rw [view,Int.natCast_zero,Int.add_zero,c] at b
    contradiction
  rintro rfl
  rw [pattern]
  intro i
  have c := exposed g 1 (46+i.val) (by omega)
  rw [frame,show a-47+↑(46+i.val:Nat)+↑(1:Nat)=a+↑i.val by omega] at c
  rw [view,c]
  exact (by decide +kernel : ∀v : Fin 5,
    (evolve 12276929368457721174388 1).testBit (46+v.val)=(4:Nat).testBit v.val) i

end Rule30.HiddenTile.Elm.Slab
