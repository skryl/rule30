import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStationCheck

/-!
Any number of complete laps may precede the stationary underflow.
Only the last 22 ticks of the approach can expose the detector to
the register. All previous ticks are covered by the periodic field.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station
open HiddenTile (Strip)
open Ruler (frame)
set_option maxHeartbeats 2500000
set_option maxRecDepth 4300

def date (f : Profile) (m : Nat) := 4352*m+delay f
def port (f : Profile) (m : Nat) : Int := 23-↑(date f m)
def echo (z : Bool) (m : Nat) : Bool := Nat.rec z (fun _ b => !b) m

def Ready (x : Row) (j : Int) (f : Profile) (b : Bool) :=
  Field x j 0 ∧ Placed x j (command f b)

variable {f : Profile} {x : Row} {j : Int} {b z : Bool} {m t : Nat}

theorem Ready.wider (h : Ready x j f b) :
    Strip x (j-23) 23 (Station.wide f b (x (j-23))) := by
  have p : Strip x (j-23) 1 (x (j-23)).toNat := by
    intro i l
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
    cases x (j-23) <;> decide
  have q : Strip x (j-23+↑(1:Nat)) 22 (command f b).seed := by
    rw [show j-23+↑(1:Nat)=j-22 by omega]
    exact h.2
  exact joint p q (by cases x (j-23) <;> decide)

theorem Ready.laps (h : Ready x j f b) (n : Nat) :
    Strip (frame x (4352*n)) (j-23) 23 (wide f b (echo (x (j-23)) n)) := by
  induction n with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact h.wider
  | succ n ih =>
    have a : Supply (frame x (4352*n)) j := by
      rw [show 4352*n=272*(16*n) by omega]
      exact h.1.supply.tail _
    have z := fly ih (finish f b _).1 (a 4352)
    rw [lap,←Ruler.add,←Nat.mul_succ] at z
    exact z

theorem Ready.atLap (h : Ready x j f b) (n : Nat) :
    Placed (frame x (4352*n)) j (command f b) := by
  intro i l
  have e := h.laps n (1+i) (by omega)
  have s (u v : Bool) : ∀q : Fin 22,(wide f u v).testBit (1+q.val)=
      (command f u).seed.testBit q.val := by cases f <;> cases u <;> cases v <;> decide
  rw [show j-23+↑(1+i:Nat)=j-22+↑i by omega] at e
  exact e.trans (s _ _ ⟨i,l⟩)

theorem Ready.arrive (h : Ready x (port f m) f b) :
    Strip (run x (date f m)) 0 23 (endWord f b (echo (x (port f m-23)) m)) := by
  have a : Supply (frame x (4352*m)) (port f m) := by
    rw [show 4352*m=272*(16*m) by omega]
    exact h.1.supply.tail _
  have z := fly (h.laps m) (finish f b _).1 (a (delay f))
  rw [(finish _ _ _).2,←Ruler.add] at z
  intro i l
  have e := z i l
  rw [frame,show port f m-↑(23:Nat)+↑i+↑(4352*m+delay f:Nat)=0+↑i by unfold port date;omega] at e
  exact e

theorem Ready.early (h : Ready x (port f m) f b) (l : t<date f m) : ¬Hit (run x t) 0 := by
  intro bad
  let j := port f m
  have z : Hit (frame x t) (-↑t) := by
    intro i r
    rw [frame,show -↑t+↑i+↑t=(0:Int)+↑i by omega]
    exact bad i r
  by_cases e : j≤ -↑t
  · exact (h.1.forever t).silent e z
  let q := date f m-1-t
  let r := delay f-1-q
  have w : q<22 := by unfold q;unfold j port at e;omega
  have d := enough f
  have p : t=4352*m+r := by unfold r;have l0 : q=4352*m+delay f-1-t := rfl;unfold date at l;omega
  have a : Supply (frame x (4352*m)) j := by
    rw [show 4352*m=272*(16*m) by omega]
    exact h.1.supply.tail _
  have v := (h.atLap m).phase a r
  rw [←Ruler.add,←p] at v
  have g := (h.1.forever t).1
  rw [Table.layer,show (25+t)%68=(25+r)%68 by omega] at g
  have covered : Strip (frame x t) (j-22) (22+272) (crossing f b r) := by
    apply joint v _ _
    · rw [show port f m-22+↑(22:Nat)=port f m by omega]
      exact g
    cases r with
    | zero => exact (Mode.cycle _).1
    | succ r =>
      rw [Mode.phase,LampStop.Octave.Half.Band.Layer]
      exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  have u : -↑t-(j-22)=(↑q:Int) := by unfold j port q;omega
  have seen := window covered (j:= -↑t) (by omega) (by omega) z
  rw [u,show (↑q:Int).toNat=q by omega] at seen
  exact clean f b ⟨q,w⟩ seen

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station
