import Rule30.LampStopOctaveHalfGate

/-!
At the divider output just one cell contains the remainder.
Forcing that cell supplies the new remainder throughout the arithmetic
and the next arrival. The quotient and the installed selector keep
their original values. These are diagnostic counterfactuals only.
-/
namespace Rule30.LampStop.Octave.Half.Gate
open HiddenFollow.Phase.Bridge (Arrival)
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Ruler (frame)

def board (j : Int) (m : Bool) (y : Row) := place j (ground (j-164) m y)
def edited (x : Row) (j : Int) (k : Nat) (d : Bool) :=
  put (run x (time k)) (j+8+↑(time k)) d

variable {x y : Row} {j : Int} {k : Nat} {m d : Bool}

theorem selector (j : Int) (m b : Bool) (y : Row) :
    put (board j m y) (j-166) b=board j b y := by
  funext i
  by_cases h : i=j-166
  · subst i
    rw [put,if_pos rfl,board,Half.west _ _ _ (by omega),ground,if_neg (by omega),
      show (j-166-(j-164-5)).toNat=3 by omega]
    cases b <;> decide
  rw [put,if_neg h,board,board,place,place]
  by_cases e : i<j-164
  · rw [if_pos e,if_pos e,ground,ground]
    by_cases l : i<j-164-5
    · rw [if_pos l,if_pos l]
    rw [if_neg l,if_neg l]
    let r : Fin 5 := ⟨(i-(j-164-5)).toNat,by omega⟩
    have z : r.val≠3 := by dsimp only [r];omega
    exact (by decide : ∀m b : Bool,∀r : Fin 5,r.val≠3 →
      (seed m).testBit r.val=(seed b).testBit r.val) m b r z
  rw [if_neg e,if_neg e]

theorem installed (h : ∀i,i<j → x i=board j m y i) :
    Strip x (j-164-5) 5 (seed m) := by
  intro i l
  rw [h _ (by omega),board,Half.west _ _ _ (by omega),ground,if_neg (by omega),
    show (j-164-5+↑i-(j-164-5)).toNat=i by omega]

theorem runGate (h : ∀i,i<j → x i=board j m y i) (a : Arrival x j 30 .high (34*k)) :
    Band.Flight (edge m) x (j-169) (endTime m k) 6 (output (arm m k) (parity k)) ∧
    Cells (frame x (time k+10)) (j-169) (arm m k) (parity k) := by
  rw [show j-169=j-164-5 by omega]
  exact crossed (issue h a) (installed h)

theorem exchange (h : Front x j (time k) d) (w : Strip x (j-5) 5 (seed m)) (b : Bool) :
    let z := edited x j k b
    Strip z (j-5+↑(time k)) 19 (joined (arm m k) b) := by
  let r := j+↑(time k)
  have g : Strip (edited x j k b) (r-5) 5 (inlet (arm m k)) := by
    intro i l
    rw [edited,put,if_neg (by dsimp only [r];omega),
      show r-5+↑i=j-5+↑i+↑(time k) by unfold r;omega]
    exact (course h w).1 _ l
  have u : Strip (edited x j k b) r 14 (code b) := by
    intro i l
    rw [edited,put]
    by_cases q : i=8
    · subst i
      rw [if_pos (by unfold r;omega)]
      cases b <;> decide
    rw [if_neg (by unfold r;omega),show r+↑i=j+↑i+↑(time k) by unfold r;omega]
    have e := h.2 i l
    rw [frame] at e
    exact e.trans ((by decide : ∀d b : Bool,∀i : Fin 14,i.val≠8 →
      (code d).testBit i.val=(code b).testBit i.val) d b ⟨i,l⟩ q)
  dsimp only
  rw [show j-5+↑(time k)=r-5 by unfold r;omega]
  exact joint g u

theorem substituted (h : Front x j (time k) d) (w : Strip x (j-5) 5 (seed m)) (b : Bool) :
    let z := edited x j k b
    let i := j-5+↑(time k)
    Band.Flight (fun t => edge m (time k+t)) z i (age (arm m k) b) 6 (output (arm m k) b) ∧
    Cells (frame z 10) i (arm m k) b := by
  have e := exchange h w b
  refine ⟨?_,outputBits e⟩
  let c := fun t => edge m (time k+t)
  have y : Band.Flight c (edited x j k b) (j-5+↑(time k)) (0+age (arm m k) b) 6 (output (arm m k) b) := by
    have f := (first m (second k) b).1
    have l : ∀r,edge m (residue (second k)+r)=c r := by
      intro r
      unfold c
      rw [edge,edge,show (residue (second k)+r)%136=(time k+r)%136 by rw [stage];omega]
    -- Rebase the fixed certificate to the physical edit time.
    have g : Band.Valid c 0 (age (arm m k) b) 19 (joined (arm m k) b) 6
        (output (arm m k) b) (route m (second k) b)=true := by
      rw [Band.Valid] at f ⊢
      have clear (r n z : Nat) :
          Band.Clear c n (0+r) z=Band.Clear (edge m) n (residue (second k)+r) z := by
        induction n generalizing r z with
        | zero => rfl
        | succ n ih =>
          rw [Band.Clear,Band.Clear,Nat.add_assoc,Nat.add_assoc,ih,Nat.zero_add,←l]
      rw [←Nat.add_zero (residue (second k)),←clear 0] at f
      exact f
    exact Band.flight (c:=c) (t:=0) (fun r l => by omega)
      (by rw [Ruler.origin];exact e) g (fun _ => rfl)
  rwa [Nat.zero_add] at y

end Rule30.LampStop.Octave.Half.Gate
