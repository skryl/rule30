import Rule30.LampStopQuintTwinPort

/-!
The intermediate XOR is a live instruction. Editing it replaces
the operand with the incoming bit XOR the replacement command.
The original bit survives. Either way, the same western continuation
receives a canonical four-way result after forty ticks.
-/
namespace Rule30.LampStop.Quint.Twin
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {x y : Row} {j : Int} {b o : Bool}

theorem launch (h : Fits x j (mount j b o y)) :
    Fits (run x 20) (j-8) (mid (j-8) b o y) := by
  have z := plain h
  rw [setup] at z
  have a := step z (valid _)
  rw [pre] at a
  have r := step a (first_valid _ _)
  rw [←run_add,show j-4-4=j-8 by omega] at r
  exact r

theorem command (h : Fits x j (mid j b o y)) : x (j-5)=(b ^^ o) := by
  rw [mid] at h
  have z := sites h 8 (by decide)
  rw [show j-13+↑(8:Nat)=j-5 by omega,literal] at z
  exact z

private theorem replace (h : Fits x j (mid j b o y)) (e : Bool) :
    Fits (put x (j-5) e) j (plant j (forced b o e) (rear (j-4) b (b ^^ e) y)) := by
  intro i l
  rw [put,h _ l]
  by_cases p : i<j-13
  · rw [if_neg (by omega),←mid_same j b o y i p,mid_same j b (b ^^ e) y i p,
      mid,plant,plant,if_pos p,if_pos p]
    rfl
  rw [mid,plant,plant,if_neg p,if_neg p,if_pos l,if_pos l]
  have f := change b o e ⟨(i-(j-13)).toNat,by omega⟩
  simp only [show (i=j-5)=((i-(j-13)).toNat=8) by apply propext;omega]
  exact f.symm

theorem read (h : Fits x j (mid j b o y)) (e : Bool) :
    Fits (run (put x (j-5) e) 20) (j-8) (face (j-8) (state b (b ^^ e)) y) := by
  have a := step (replace h e) (forced_valid b o e)
  rw [rear] at a
  have r := step a (last_valid _ _)
  rw [←run_add,show j-4-4=j-8 by omega] at r
  exact r

theorem natural (h : Fits x j (mid j b o y)) :
    Fits (run x 20) (j-8) (face (j-8) (state b o) y) := by
  rw [mid] at h
  have a := step h (middle_valid _ _)
  rw [rear] at a
  have r := step a (last_valid _ _)
  rw [←run_add,show j-4-4=j-8 by omega] at r
  exact r

def edited (x : Row) (j : Int) (e : Bool) := put (run x 20) (j-13) e

theorem execute (h : Fits x j (mount j b o y)) :
    run x 20 (j-13)=(b ^^ o) ∧
    Fits (run x 40) (j-16) (face (j-16) (state b o) y) ∧
    ∀e,Fits (run (edited x j e) 20) (j-16) (face (j-16) (state b (b ^^ e)) y) := by
  have z := launch h
  simp only [edited,←show j-8-5=j-13 by omega,←show j-8-8=j-16 by omega]
  rw [show 40=20+20 by decide,run_add]
  exact ⟨command z,natural z,read z⟩

theorem consumed (h : Fits x j (mount j b o y)) :
    Fits (run (edited x j (!(b ^^ o))) 20) (j-16) (face (j-16) (state b (!o)) y) := by
  have r := (execute h).2.2 (!(b ^^ o))
  rw [show (b ^^ (!(b ^^ o)))=(!o) by cases b <;> cases o <;> decide] at r
  exact r

end Rule30.LampStop.Quint.Twin
