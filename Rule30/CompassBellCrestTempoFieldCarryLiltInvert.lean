import Rule30.CompassBellCrestTempoFieldCarryLiltSamples

/-! Recover the complete interval by left permutivity, then read every primer tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile (Strip)
open Rule30.HiddenTile.Pace (roll)
open Routing.Op (LeftEq)

variable {x y : Row} {b : Bool} {i k : Nat}

theorem invert (h : LeftEq x (Recur.load b y)) (g : Has x 0 (slow true)) :
    Strip x (-2310) 2390 (pad b) := by
  let z : Row := fun j => if -2310≤j ∧ j<0 then (pad b).testBit (j+2310).toNat else x j
  have s : Strip z (-2310) 2390 (pad b) := by
    intro i l
    unfold z
    split
    · rw [show ((-2310:Int)+↑i+2310).toNat=i by omega]
    have u := Rule30.HiddenTile.Strip.trim g.1
      (show 80≤(slow true).size from Nat.le_trans (by decide) (Choral.checked true).1)
      (upper b).symm
    have a := u (i-2310) (by omega)
    rw [cutBit _ _ (by omega),show 2310+(i-2310)=i by omega,
      show (0:Int)+↑(i-2310:Nat)= -2310+↑i by omega] at a
    exact a
  have e (d : Nat) : ∀j : Int,-↑d≤j → x j=z j := by
    induction d with
    | zero =>
      intro j l
      exact (if_neg (by omega : ¬(-2310≤j ∧ j<0))).symm
    | succ d ih =>
      intro j l
      by_cases p : -↑d≤j
      · exact ih _ p
      by_cases r : -2310≤j
      · apply Classical.byContradiction
        intro q
        have f : Rightmost x z j := ⟨q,fun m a => ih m (by omega)⟩
        let i := (j+2310).toNat
        obtain ⟨t,lo,c⟩ := witness h i (by unfold i;omega)
        have u := (Duo.rolled s t) i (by omega)
        rw [show (-2310:Int)+↑i+↑t=j+↑t by unfold i;omega] at c
        rw [show (-2310:Int)+↑t+↑i=j+↑t by unfold i;omega] at u
        exact (f.after t).1 (c.trans u.symm)
      exact (if_neg (by omega : ¬(-2310≤j ∧ j<0))).symm
  intro i l
  exact (e 2310 _ (by omega)).trans (s i l)

theorem samples (h : LeftEq x (Choral.cover b y)) (s : x 0=true)
    (l : i<1100) : run x (7514+i) (-8720)=(history b).testBit i := by
  have p := primed h
  rw [s] at p
  have u := Duo.rolled (invert p.1 p.2.2) i
  have r := (u (1104-i) (by omega)).trans (pair b _ l).2
  rw [depart,Rule30.HiddenTile.Fir.view_run,←run_add,Rule30.HiddenTile.Fir.view,
    show (-7514:Int)+(-2310+↑i+↑(1104-i:Nat))= -8720 by omega] at r
  exact r

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
