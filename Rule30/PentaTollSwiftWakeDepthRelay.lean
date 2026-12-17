import Rule30.PentaTollSwiftWakeDepth

/-!
A generated carry on a high-period ray can reverse all future
reports. Two runs with the same literal word differ initially at
only site 7. At a late relay the ray through the same site has a
common early history, since it starts far west of the only change.
On a prefix of ones the returned carries differ, so at least one
stationary relay uses a bit of high moving period. That bit acts
immediately, by Rule 30, at the neighboring site to the west.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Depth
open Switch
open Rule30.Two.Feedback
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {x y : Row} {c : Bool} {w : List Bool} {j n : Nat}

theorem westStep (h : Five.Held x y (latch c)) :
    x 5=true ∧ x 6=false ∧ x 7=c ∧
      run x 1 6=(!c) ∧ run x 2 5=c := by
  have a : (Five.packet (latch c)).testBit 5=true ∧
      (Five.packet (latch c)).testBit 6=false ∧
      (Packet.evolve (Five.packet (latch c)) 1).testBit 5=(!c) := by
    cases c <;> decide +kernel
  have b := latchCells h
  exact ⟨(h.data 5 (by decide)).symm.trans a.1,(h.data 6 (by decide)).symm.trans a.2.1,
    b.1,((h.data.after (m:=6) 1 (by decide)) 5 (by decide)).symm.trans a.2.2,b.2⟩

theorem passes (w : List Bool) (a : Open w 0) (l : j≤w.length) (c : Bool) :
    Switch.carry c w j=c := by
  have e := overflow c w j
  have p (i : Nat) (m : i<j) : Line.bit w i=true := a i (by omega) (by omega)
  cases c
  · exact Bool.eq_false_iff.mpr fun g => Bool.noConfusion (e.mp g).1
  exact e.mpr ⟨rfl,p⟩

private theorem common (w : List Bool) (l : 2*2^n≤Switch.time j) :
    let u := Switch.time j%2^n
    let b := ray 7 (Switch.time j)
    Ruler.frame (Switch.row true w) u b=Ruler.frame (Switch.row false w) u b := by
  dsimp only
  have v := Nat.mod_lt (Switch.time j) (Nat.two_pow_pos n)
  rw [Ruler.frame,Ruler.frame,←Bool.not_false,Switch.literal]
  apply light_cone
  intro i _ b
  rw [flip7,if_neg (by unfold ray at b;omega)]

theorem crossing (a : Open w 0) (l : j≤w.length) (d : 2*2^n≤Switch.time j) :
    ∃ c : Bool,Cross (Switch.row c w) 7 (Switch.time j) n := by
  let u := Switch.time j%2^n
  let z := Ruler.frame (Switch.row false w) u (ray 7 (Switch.time j))
  have e (b : Bool) : Ruler.frame (Switch.row b w) u (ray 7 (Switch.time j))=z := by
    cases b
    · rfl
    exact common w d
  refine ⟨!z,u,Switch.time j/2^n,(Nat.mod_add_div _ _).symm,?_⟩
  rw [e,(switchAt (seeded _ _) j l).1,passes w a l]
  simp

theorem control (a : Open w 0) (l : j<w.length) (d : 2*2^n≤Switch.time (j+1)) :
    ∃ c : Bool,
      let x := Switch.row c w
      let t := Switch.time (j+1)
      let y := run x t
      Cross x 7 t n ∧ y 7=Switch.line x j ∧ y 5=true ∧ y 6=false ∧
      run y 1 6=(!y 7) ∧ run y 2 5=y 7 ∧
      ((∃ v,Toll.plate.fires (run y v)) ↔ y 7=true) ∧
      ((∃ v,Toll.plate.fires (run (flip7 y) v)) ↔ y 7=false) := by
  obtain ⟨b,e⟩ := crossing a (j:=j+1) l d
  have h := seeded b w
  have r := resume h (j:=j+1) l
  rw [Switch.Ready,placed] at r
  obtain ⟨p,q,f,g,u⟩ := westStep r
  obtain ⟨t,m,s⟩ := generatedControl h l (fun i _ b => a i (by omega) b)
  exact ⟨b,e,t,p,q,by rw [f,g],by rw [f,u],by rw [t];exact m,by rw [t];exact s⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Depth
