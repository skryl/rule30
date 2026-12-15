import Rule30.CompassGrowthCounterRacePairTagCode

/-!
A reusable stationary interface. Raising either of two length
pins on the terminating singleton, at the command itself, now
gives the live pair. This change preserves the original head.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
open Queue.Flare (bit)
open Stop (detector)
open Beacon (Marker)
open Center.Reverse (word short)

def Cycle (z : Row) := ∀t,Cancel.Held (run z t) ((9+t)%11)
def raiseAt (z : Row) (i : Int) := Growth.replace z i true
def cold (n : Nat) := run (seed n (some false)) (start n 0)
def spin (n j : Nat) := run (seed n (some true)) (start n j)

variable {z : Row} {i : Int}

theorem held (h : Cancel.Held z 9) : Cycle z := by
  intro t
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [run,show (9+(t+1))%11=((9+t)%11+1)%11 by omega]
    exact Cancel.Held.tick ih (by omega)

theorem raised (n : Nat) (h : i=10 ∨ i=11) :
    cold n i=false ∧ (∀j,j≠i → raiseAt (cold n) i j=cold n j) ∧ Cycle (raiseAt (cold n) i) := by
  have f (j : Int) (e : j<15) : cold n j=standby j := by
    rw [cold,seed,if_neg (by decide),start_eq,Nat.mul_zero,Nat.add_zero,standby_row n _ e]
  refine ⟨?_,fun _ d => if_neg d,held ⟨?_,?_⟩⟩
  · rw [f _ (by omega)]
    rcases h with rfl|rfl <;> decide
  · intro j e
    rw [raiseAt,Growth.replace,if_neg (by omega),f _ (by omega),standby,if_pos e]
    apply Queue.Flare.same
    unfold Cancel.color
    omega
  rw [Center.words_equal (x:=raiseAt (cold n) i) (y:=raiseAt standby i) (b:=6)
    (fun j e => by rw [raiseAt,raiseAt,Growth.replace,Growth.replace,f _ (by omega)])]
  rcases h with rfl|rfl <;> decide +kernel

theorem running (n j : Nat) : Cycle (spin n j) := by
  intro t
  rw [spin,seed,if_pos rfl,start_eq,←run_add,
    show Cancel.meet n+6+11*j+t=Cancel.meet n+(6+11*j+t) by omega,run_add,
    show (9+t)%11=(3+(6+11*j+t))%11 by omega]
  exact joined n _

theorem Cycle.hold (h : Cycle z) : Loaded z true := by
  exact held_loaded (h 0)

theorem Cycle.again (h : Cycle z) (j : Nat) : Cycle (run z (11*j)) := by
  intro t
  rw [←run_add,show (9+t)%11=(9+(11*j+t))%11 by omega]
  exact h _

theorem Cycle.marker (h : Cycle z) : Marker (step z) 0 := by
  have p (t : Nat) : Cancel.Held (run (step z) t) ((10+t)%11) := by
    change Cancel.Held (run (run z 1) t) _
    rw [←run_add,show (10+t)%11=(9+(1+t))%11 by omega]
    exact h _
  have r := (p 0).1
  rw [run,show (10+0)%11=10 by decide] at r
  have a := h.hold.next
  have e : step z 6=true := by
    have g : z 5=false := by
      have f := (h 0).1 5 (by decide)
      rw [run] at f
      exact f.trans (by decide)
    rw [step]
    change localRule (z 5) (z 6) (z 7)=true
    rw [g,h.hold.six,h.hold.seven];decide
  refine ⟨?_,a.eight,a.nine,a.ten⟩
  intro j l
  change j<8 at l
  by_cases d : j<6
  · rw [r _ d]
    apply Queue.Flare.same
    unfold Cancel.color Beacon.edge Queue.Flare.gate
    omega
  rcases show j=6 ∨ j=7 by omega with rfl|rfl
  · exact e.trans (by decide)
  exact a.seven.trans (by decide)

theorem Cycle.safe (h : Cycle z) : ¬detector.eventually z := by
  rintro ⟨t,e⟩
  exact (h t).1.quiet (by decide) (by unfold Cancel.color;omega) ((Stop.fires _).mp e)

theorem Cycle.clock (h : Cycle z) (t : Nat) : run z t 4=PairTag.clock (9+t) := by
  rw [(h t).1 _ (by decide),PairTag.clock]
  apply Queue.Flare.same
  unfold Cancel.color
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
