import Rule30.CompassTritLines

/-!
Two literal local samples detect division on the plain board.
For every x the later arithmetic choice at low width one has
one fixed physical site and tick relative to the initial row.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Packet (evolve)
open Ruler (frame)
open Sweep (target)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem rays : plain.tap 0= -9 ∧ plain.tap 2= -16 ∧ plain.tap 5= -27 := by
  exact ⟨line (d:=9) (by decide) (by decide +kernel),
    line (d:=16) (by decide) (by decide +kernel),
    line (d:=27) (by decide) (by decide +kernel)⟩

theorem sampleDate : plain.sample 0 0=416 := by
  have a := stripe 16 65 0
  have b : plain.lane 0 1=true := by
    rw [Sweep.Panel.lane,Chime.Panel.fromSeed,rays.2.1]
    change frame plain.e.seed 65 (-16)=true
    exact a.symm.trans (by decide +kernel)
  rw [Sweep.Panel.sample,Sweep.Panel.shift,b]
  rfl

theorem edgeSignal (n : Nat) :
    (Rule30.run (plain.row n) 3 (-6) && !Rule30.run (plain.row n) 416 400)=
      decide (target n=0) := by
  have a : plain.source= -2 := rfl
  have e : plain.distance 0=7 := by
    have g := (plain.geometry 0).2.1
    rw [a,rays.1] at g
    omega
  rw [←plain.divides,Panel.drop,e,a,Sweep.Panel.test,sampleDate,rays.2.1]
  rfl

theorem decideNext (x : Nat) :
    Rule30.run (plain.row (left 0 x)) 12512 12485=true ∧
      Rule30.run (plain.row (right 0 x)) 12512 12485=false ∧
      registers 1 (step (step (left 0 x)))=⟨x,1⟩ ∧
      registers 1 (step (step (right 0 x)))=⟨x+1,2⟩ := by
  obtain ⟨a,b,_⟩ := plain.select 0 x
  rw [Panel.flag,plain.date,rays.2.2,show plain.P=32 from rfl,show 32*391=12512 by decide,frame,show (-27:Int)+↑(12512:Nat)=12485 by decide] at a b
  exact ⟨a,b,(outcomes 0 x).2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Trit
