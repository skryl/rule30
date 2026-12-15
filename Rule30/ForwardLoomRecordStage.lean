import Rule30.ForwardLoomBalanceCompare
import Rule30.ForwardLoomEscortCode

/-! Reserve enough room for the whole source path. The pin can
be opened earlier using only the input's preceding boundary pairs. -/
namespace Rule30.ForwardLoom.Balance
open Weave (Script score)
open Ruler (frame)
open Scale (detector)
open Quick.Seven.Library.Steer.Back (repair restore)
open Rotor.Front.Pair.Compass.Queue.Flare

structure Station extends Escort.Gate where
  reserve : Nat
  fits : toGate.ticks≤reserve

namespace Station
variable (s : Station) (x : Row)

def tape := Escort.guard s.reserve s.program
def threshold := s.limit+s.reserve
def point := Scale.pin s.tape
def ray := s.point-↑s.ticks
def stage := repair x s.ticks (s.point-1) (board (run x s.ticks) s.tape s.threshold)

theorem far : 1402*↑s.reserve<Scale.start s.tape := Escort.distance ..

theorem restored :
    run (s.stage x) s.ticks=board (run x s.ticks) s.tape s.threshold ∧
    ∀u≤s.ticks,∀i>s.point-1-↑s.ticks+↑u,run (s.stage x) u i=run x u i := by
  apply restore
  intro i hi
  exact above _ _ _ (by unfold point at hi;omega)

theorem dummy (y : Row) (a : 0<s.ticks) :
    s.stage x=repair x s.ticks (s.point-1) (board y s.tape s.threshold) := by
  have e : ∀ i≤s.point-1,
      board (run x s.ticks) s.tape s.threshold i=board y s.tape s.threshold i :=
    fun i hi => below _ _ _ _ (by unfold point at hi;omega)
  unfold stage
  generalize s.ticks=z at *
  cases z with
  | zero => omega
  | succ z => rw [repair,repair,Key.identical e]

theorem after (u : Nat) : run (s.stage x) (s.ticks+u)=
    run (board (run x s.ticks) s.tape s.threshold) u := by
  rw [run_add,(s.restored x).1]

theorem lower :
    Weave.Cold (run (s.stage x) s.ticks) (Scale.start s.tape) 17
      (Scale.wire s.tape s.threshold) := by
  rw [(s.restored x).1]
  exact (ready ..).1.1

theorem before {u : Nat} (e : u≤s.ticks) : ¬detector.fires (run (s.stage x) u) := by
  apply Escort.clear (s.lower x) _ _ e
  · have := s.far
    have := s.fits
    omega
  rw [Scale.geometry,Scale.stop]
  omega

theorem during {u : Nat} (e : u≤s.reserve) :
    ¬detector.fires (run (s.stage x) (s.ticks+u)) := by
  intro f
  rw [run_add] at f
  have a := (Scale.fires _ _).mp f
  obtain ⟨v,b,c⟩ := Scale.shadow (s.lower x) u
  have := s.far
  apply Scale.noKey b (q:=-↑u) (by omega)
  · rw [Scale.geometry,Scale.stop,threshold]
    omega
  apply Scale.last
  intro i hi
  rw [←c _ (by omega),show -↑u-64+↑i= -64-↑u+↑i by omega]
  exact a i hi

theorem quiet {u : Nat} (e : u≤s.ticks+s.reserve) : ¬detector.fires (run (s.stage x) u) := by
  by_cases l : u≤s.ticks
  · exact s.before x l
  rw [show u=s.ticks+(u-s.ticks) by omega]
  exact s.during x (by omega)

theorem event :
    detector.eventually (s.stage x) ↔
      score s.tape (run x s.ticks s.point)≠s.threshold := by
  rw [point,←result,(s.restored x).1.symm]
  constructor
  · rintro ⟨u,f⟩
    have b : s.ticks≤u := Nat.le_of_not_ge (fun h => s.before x h f)
    exact ⟨u-s.ticks,by rwa [←run_add,Nat.add_sub_of_le b]⟩
  rintro ⟨u,f⟩
  exact ⟨s.ticks+u,by rwa [run_add]⟩

def lowerEdge := border s.tape s.threshold-32*↑s.ticks
def western := phase0 s.tape s.threshold-71*↑s.ticks
def edge := s.lowerEdge-((s.western-47)%143)

theorem wall : Base (s.stage x) s.edge 47 := by
  have a : Base (run (s.stage x) s.ticks) (border s.tape s.threshold)
      (phase0 s.tape s.threshold) := by rw [(s.restored x).1];exact Balance.base _ _ _
  have b : Base (s.stage x) s.lowerEdge s.western := Back.past a
  intro i hi
  unfold edge at hi ⊢
  rw [b _ (by omega)]
  exact same (by omega)

end Station
end Rule30.ForwardLoom.Balance
