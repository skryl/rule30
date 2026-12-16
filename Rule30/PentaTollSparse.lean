import Rule30.PentaTollScreen

/-! Thirty-one required highs cover every early offset from
101 through 17,745 via the blank interval before the flight.
The same eight samples synchronize shorter offsets on both sides.
Only 39 observations of one stationary cell are used. -/
namespace Rule30.Penta.Toll
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home hiding anchor mark
open Rule30.Two.Feedback.Five (State)
open Rotor.Front.Pair.Compass (stock bit)
set_option Elab.async false
variable {k t : Nat} {m : Film} {v : Nat → State}

def extra (j : Fin 31) :=
  [0,3,3,3,0,0,0,0,0,1,0,6,1,0,0,2,2,2,4,2,1,0,1,0,0,5,0,0,0,1,1][j.val]!
def probe (j : Fin 31) := 31+570*j.val+extra j
def sparse (m : Film) (t : Nat) :=
  (∀j : Fin 8,m (t+(319+j.val)) (-5590)=beat 0 (319+j.val)) ∧
  (∀j : Fin 31,m (t+probe j) (-5590)=true)

theorem highs (j : Fin 31) : extra j≤6 ∧ beat 0 (probe j)=true := by
  decide +revert +kernel

theorem matchAt.sparse (h : matchAt m t) : sparse m t := by
  refine ⟨fun j => h _ (by omega),?_⟩
  intro j
  obtain ⟨l,e⟩ := highs j
  exact (h _ (by unfold probe;omega)).trans e

theorem Screen.excluded (h : Screen m v) (e : sparse m t)
    (a : t<anchor k) (l : anchor k≤t+17745) : False := by
  let d := anchor k-t
  have q : t+d=anchor k := by unfold d;omega
  by_cases b : d<101
  · have w := sync 1 (202-d) (by
      intro j
      rw [←e.1 j,show t+(319+j.val)=anchor k+(319+j.val-d) by omega,
        h.hears _ _ (by omega),beat,beat,if_neg (by omega),if_neg (by omega),stock,stock]
      exact bit.same (by omega))
    omega
  let j : Fin 31 := ⟨(d-101)/570,by omega⟩
  have r : j.val=(d-101)/570 := rfl
  have u := (highs j).1
  let z := 965+probe j-d
  have o : 325≤z ∧ z≤905 := by unfold z probe;omega
  have p := h.blank k o.1 o.2
  rw [show depart k+z=t+probe j by unfold anchor at q;unfold depart z;omega,e.2] at p
  contradiction

end Rule30.Penta.Toll
