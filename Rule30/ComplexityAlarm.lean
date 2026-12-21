import Rule30.BobbinLogicTailPrimeRotorCap
import Rule30.ComplexityRegular

/-!
A fixed occurrence problem for an arbitrary sequence of binary commands.
The stencil uses positive pins only. Each output reads the same 15 sites
regardless of the size, shape or inputs of the computation.
-/
namespace Rule30.Complexity.Uniform.Alarm
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
open Rotor.Cap (detector)
open HiddenTile.Restart (Past)
set_option maxHeartbeats 5000000
set_option maxRecDepth 9500
set_option Elab.async false

variable {α : Type} (p : Plan α) (v : α → Bool)

def base := Rotor.Cap.board (p.map (load (fun _=>false)))

def wire (i : Int) : Pin α :=
  if i < -↑(Rotor.Cap.stop p.length) then literal (base p i)
  else
    let z := -10984+i-↑(Rotor.Program.anchor p.length)
    if -↑(36+9586*p.length:Nat)<z then layout z [] p else literal (base p i)

def row : Row := fun i => load v (wire p i)

theorem projects : row p v=Rotor.Cap.board (p.map (load v)) := by
  funext i
  by_cases h : i < -↑(Rotor.Cap.stop p.length)
  · simp only [row,wire,if_pos h,value,base,Rotor.Cap.board,List.length_map]
  simp only [row,wire,if_neg h,base,Rotor.Cap.board,List.length_map,
    Rotor.Cap.station,HiddenTile.Fir.view]
  split
  next u =>
    rw [cell,List.nil_append,Rotor.Program.copied _ _ (by rw [List.length_map];exact u),
      List.length_map]
  next u =>
    rw [value]
    apply Rotor.Program.fixed
    · rw [List.length_map,List.length_map]
    rw [List.length_map]
    omega

theorem background :
    Past (row p v) (-4*↑(Rotor.Cap.stop p.length)) ∧
    ∀i : Int,10984+↑(Rotor.Program.anchor p.length)<i → row p v i=false := by
  rw [projects]
  constructor
  · simpa only [List.length_map] using Rotor.Cap.west (p.map (load v))
  intro i h
  apply Rotor.Cap.east
  rwa [List.length_map]

theorem occurs :
    detector.eventually (row p v) ↔ execute v p 2≠2 := by
  rw [projects,Rotor.Cap.eventually]
  change decide (execute v p 2=2)=false ↔ _
  simp

theorem first (h : execute v p 2≠2) :
    ∃t, t+48=Rotor.Cap.stop p.length ∧ detector.fires (Rule30.run (row p v) t) ∧
      ∀s<t, ¬detector.fires (Rule30.run (row p v) s) := by
  have g := (occurs p v).mpr h
  rw [projects,Rotor.Cap.eventually] at g
  have r := Rotor.Cap.positive g
  rw [List.length_map] at r
  rw [projects]
  exact ⟨_,r⟩

end Rule30.Complexity.Uniform.Alarm
