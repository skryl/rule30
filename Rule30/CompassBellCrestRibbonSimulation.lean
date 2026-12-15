import Rule30.CompassBellCrestRibbonRead

/-!
Every tape initializes the same simulation. The state comparison
uses gaps of 22, 22, 242 ticks, even after source exhaustion.
The detector still watches all sites of its pattern every tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
open Pulse (Word)
open Queue.Flare
open Queue.Flare.Relay (target program atStep oneMore)
open Relay (Before earlier stamp strobe gap alarm literal listen force)

def scene (w : Word) (j : Nat) := run (code.row w) (stamp j)

variable {w : Word} {j : Nat}

theorem clearUntil (h : Before w j) (t : Nat) (l : t<stamp j) :
    ¬alarm.fires (run (code.row w) t) := by
  rw [literal,encoded]
  rcases all w with ⟨_,u⟩|⟨k,m,p⟩
  · exact fun q => silent u ⟨_,q⟩
  have a := earlier h m
  exact (fired p).2 _ (by unfold stamp at l;omega)

theorem markAt (m : target.marked (atStep w j)) : j%3=1 := by
  have a : (atStep w j).tape≠[] := by
    intro g
    have e := m.2
    rw [g] at e;contradiction
  rw [←phaseAt a]
  exact congrArg Fin.val m.1

def sim : Simulation (@CTS.next program) target.marked alarm where
  Rel s x := ∃ w j, Before w j ∧ s=atStep w j ∧ x=scene w j
  finish := by
    rintro _ _ ⟨w,j,h,rfl,rfl⟩ m
    have d := markAt m
    obtain ⟨k,rfl⟩ : ∃ k,j=3*k+1 := ⟨j/3,by omega⟩
    refine ⟨18,?_⟩
    rw [literal,scene,strobe]
    exact ((readout h).mpr m).1
  advance := by
    rintro _ _ ⟨w,j,h,rfl,rfl⟩ m
    have d := (gap j).1
    refine ⟨stamp (j+1)-stamp j,by omega,⟨w,j+1,h.next m,?_,?_⟩,?_⟩
    · rw [atStep,atStep,oneMore]
    · rw [scene,scene,←run_add,Nat.add_sub_of_le (by omega)]
    intro t l
    rw [scene,←run_add]
    exact clearUntil (h.next m) _ (by omega)

theorem initial (w : Word) : sim.Rel (CTS.initial program w) (code.row w) :=
  ⟨w,0,fun _ l => by omega,rfl,rfl⟩

theorem localized (w : Word) :
    alarm.eventually (code.row w) ↔ Halts CTS.next target.marked (CTS.initial program w) :=
  (sim.correct (initial w)).symm

theorem contacts {k : Nat} (h : Before w (3*k+1)) :
    let y := scene w (3*k+1)
    run (code.row w) (listen k-1) 12=true ∧
    (atStep w (3*k+1)).tape.head?.getD false= !y 12 ∧
    (first y 18 ↔ target.marked (atStep w (3*k+1))) ∧
    first (force y false) 18 ∧ ∀ j<29, ¬lit (run (force y true) j) := by
  dsimp only [scene]
  rw [strobe]
  exact ⟨(checked h).1,head h,readout h,wire h⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
