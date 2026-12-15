import Rule30.CompassQueueFlareGroveClock

/-! Every source command before a mark advances by a positive
number of physical ticks with silence throughout the gap. The state
label uses the entire orbit row. The alarm uses four adjacent cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state plus)
open Bell.Crest.Scan.Relay (tape Fault FaultAt Form FirstMark Clear scale size)
open Cut.Double (testAt deadline)

variable {d e i j k : Nat} {w v : Word}

def sim : Simulation (@CTS.next program) target.marked Cut.panel where
  Rel s x := ∃ d w j, w.length=2^d ∧ Before d w j ∧
    s=atStep (input d w) j ∧ x=view d w j
  finish := by
    rintro _ _ ⟨d,w,j,h,a,rfl,rfl⟩ m
    exact ⟨0,(a.visible h).mpr m⟩
  advance := by
    rintro _ _ ⟨d,w,j,h,a,rfl,rfl⟩ m
    have b := (pace j).1
    refine ⟨time (j+1)-time j,by omega,⟨d,w,j+1,h,a.next h m,?_,?_⟩,?_⟩
    · exact (Focus.Path.successor _ _ _).symm
    · rw [view,view,←run_add,Nat.add_sub_of_le (by omega)]
    intro t l
    rw [view,←run_add]
    exact (a.next h m).quiet h _ (by omega)

theorem start (h : w.length=2^d) :
    sim.Rel (home (input d w)) (code.row (input d w)) :=
  ⟨d,w,0,h,fun _ l => by omega,rfl,rfl⟩

theorem intrinsic (h : w.length=2^d) :
    Cut.panel.eventually (code.row (input d w)) ↔
      Halts CTS.next target.marked (home (input d w)) :=
  (sim.correct (start h)).symm

theorem immediate {s : Entry} {x : Row} (a : sim.Rel s x) :
    Cut.panel.fires x ↔ target.marked s := by
  obtain ⟨d,w,j,h,g,rfl,rfl⟩ := a
  exact g.visible h

theorem current (a : Before d w j) (h : w.length=2^d) :
    Bell.Crest.Scan.Relay.Live (Cut.Double.stretch (pack d w)) (time j) := by
  refine ⟨Cut.Double.form (form _ _),fun t l => ?_⟩
  have g := a.wait h t (by omega)
  rwa [installed h,Cut.Double.identity,Bell.Crest.Scan.Relay.encoded] at g

theorem unique {s r : Entry} {x : Row} (a : sim.Rel s x) (b : sim.Rel r x) : s=r := by
  obtain ⟨d,w,i,h,f,rfl,u⟩ := a
  obtain ⟨e,v,j,g,l,rfl,q⟩ := b
  rw [view,installed h,Cut.Double.identity,Bell.Crest.Scan.Relay.encoded] at u
  rw [view,installed g,Cut.Double.identity,Bell.Crest.Scan.Relay.encoded] at q
  obtain ⟨y,z⟩ := Bell.Crest.Scan.Relay.uniqueRow (current f h) (current l g) (u.symm.trans q)
  obtain ⟨rfl,rfl⟩ := recover h g (Cut.Double.injective (form _ _) (form _ _) y)
  have c : i=j := by unfold time at z;split at z <;> split at z <;> omega
  rw [c]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
