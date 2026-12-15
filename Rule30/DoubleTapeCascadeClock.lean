import Rule30.DoubleTapeCascadeLoad

/-! A sharper return time for the first digit, independent of all
later digits and of every lower cell. -/
set_option Elab.async false
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
open Ruler

def seed (d : Digit) : Nat :=
  match d.val with
  | 0 => 388125
  | 1 => 388205
  | 2 => 388117
  | _ => 388195

private def Four (w a b c : Nat) :=
  trail w 128=a ∧ trail a 128=b ∧ trail b 128=c ∧ trail c 128=w

section
set_option maxRecDepth 6500
set_option maxHeartbeats 15000000

private theorem zero : Four 388125 388120 388125 388120 := by
  unfold Four
  decide +kernel

private theorem one : Four 388205 388204 388205 388204 := by
  unfold Four
  decide +kernel

private theorem two : Four 388117 388114 388117 388114 := by
  unfold Four
  decide +kernel

private theorem three : Four 388195 388193 388194 388192 := by
  unfold Four
  decide +kernel

end

variable {x : Row} {d : Digit}

private theorem advance {w : Nat} (h : Strip x 19 w) (k : Nat) :
    Strip (frame x (101*k)) 19 (trail w k) := by
  induction k generalizing x w with
  | zero => rw [Nat.mul_zero,Ruler.origin,trail];exact h
  | succ k ih =>
    rw [show 101*(k+1)=101+101*k by omega,add,trail]
    exact ih h.chunk

private theorem Four.step {w a b c : Nat} (f : Four w a b c) (h : Strip x 19 w) :
    Strip (frame x 51712) 19 w := by
  obtain ⟨p,q,r,s⟩ := f
  have u := advance h 128
  rw [p] at u
  have v := advance u 128
  rw [q,←add] at v
  have y := advance v 128
  rw [r,←add] at y
  have z := advance y 128
  rw [s,←add] at z
  exact z

private theorem cycle (h : Strip x 19 (seed d)) : Strip (frame x 51712) 19 (seed d) := by
  rcases (show ∀ d : Digit, d=0 ∨ d=1 ∨ d=2 ∨ d=3 by decide) d with rfl|rfl|rfl|rfl
  · exact zero.step h
  · exact one.step h
  · exact two.step h
  exact three.step h

private theorem seedFits (edge : Rightmost x (stock 1928) 200)
    (s : Fits (frame x 1) 184 16 (word d)) : Fits x 184 19 (seed d) := by
  have front : x 200=true ∧ x 201=false ∧ x 202=true := by
    rw [edge.2 201 (by decide),edge.2 202 (by decide)]
    have e : stock 1928 200=false := by decide
    refine ⟨(show ∀ a b : Bool, a≠b → b=false → a=true by decide) _ _ edge.1 e,
      by decide,by decide⟩
  have check (d : Digit) :
      (seed d).testBit 16=true ∧ (seed d).testBit 17=false ∧ (seed d).testBit 18=true ∧
      ∀ i : Fin 16, (seed d).testBit i.val=((word d).testBit i.val ^^
        ((seed d).testBit (i.val+1) || (seed d).testBit (i.val+2))) := by
    decide +revert +kernel
  have eq (k i : Nat) (hi : i<19) (lo : 19≤i+k) : x (184+i)=(seed d).testBit i := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      obtain ⟨a,b,c,step⟩ := check d
      by_cases little : i<16
      · have e := s i little
        rw [tick,show (184:Int)+i+1=184+↑(i+1:Nat) by omega,
          show (184:Int)+i+2=184+↑(i+2:Nat) by omega,ih (i+1) (by omega) (by omega),
          ih (i+2) (by omega) (by omega)] at e
        have a := step ⟨i,little⟩
        dsimp only at a
        rw [a,←e]
        exact (show ∀ a b : Bool, a=(a ^^ b ^^ b) by decide) _ _
      rcases (show i=16 ∨ i=17 ∨ i=18 by omega) with rfl|rfl|rfl
      · exact front.1.trans a.symm
      · exact front.2.1.trans b.symm
      exact front.2.2.trans c.symm
  exact fun i hi => eq 19 i hi (by omega)

theorem firstReturn (edge : Rightmost x (stock 1928) 200)
    (s : Fits (frame x 1) 184 16 (word d)) : Returns x 184 51712 := by
  have h : Strip (shift x 2) 19 (seed d) := by
    have bound (d : Digit) : seed d<2^19 := by decide +revert +kernel
    refine ⟨bound _,?_,?_⟩
    · intro i hi
      rw [shift,show (201:Int)-↑(19:Nat)+i+2=184+i by omega]
      exact seedFits edge s i hi
    intro j hi
    rw [shift,edge.2 _ (by omega),stock,stock]
    exact bit.same (by omega)
  have g := cycle h
  rw [move] at g
  intro j lo
  by_cases big : 203≤j
  · have e := (g.2.2 (j-2) (by omega)).trans (h.2.2 (j-2) (by omega)).symm
    rwa [shift,shift,Int.sub_add_cancel] at e
  let i := (j-184).toNat
  have e := (g.2.1 i (by unfold i;omega)).trans (h.2.1 i (by unfold i;omega)).symm
  rwa [shift,shift,show (201:Int)-↑(19:Nat)+i+2=j by unfold i;omega] at e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
