import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerLow
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerHigh

/-! The exact change of clock and first disturbance for any
incoming count. Both low bits are available through phase and arrival.
No nominal departure date occurs in the stock. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 3400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
variable {x : Row} {n k t j : Nat} {s : RingScan.Tape}

def low (k : Nat) := decide (k%2=1)
def upper (k : Nat) := low (k/2)
theorem value (k : Nat) : k=2*(k/2)+(low k).toNat := by
  by_cases h : k%2=1 <;> simp [low,h] <;> omega

structure Output (x : Row) (n k : Nat) : Prop where
  quiet : ∀i<date k,trit x n i=turn i
  active : Shows (frame x (date k)) n (Checker.active (low k))

theorem casesOK (b : Bool) :
    ∃c,Field.Pair.Prime.parts (entry b) (exitWord b) c 589 converter=true := by
  cases b
  · exact ⟨_,certifiedLow⟩
  exact ⟨_,certifiedHigh⟩

theorem quietStrip (h : Before x n 0 t) (u : Strip x n 589 converter)
    (v : 58*j≤t) : Strip (frame x (58*j)) n 589 converter := by
  have e : (Rearm.carrier 0 58).length=58 := by simp [Rearm.carrier]
  rw [←e]
  apply u.repeat
  · intro i
    have z := cycle
    conv => rhs; rw [←z,Nat.testBit_mod_two_pow]
    simp [phaseAt,i.isLt]
  intro r l
  rw [e,show 58*r=29*(2*r) by omega]
  exact h.later (by omega)

theorem quietPair (h : Before x n 0 t) (u : Strip x n 589 converter) (l : j<t) :
    trit x (n+589) j=turn j := by
  have g := quietStrip h u (j:=j/58) (by omega)
  have b := h.short (i:=j) (by omega)
  have v : Shows (frame x (58*(j/58))) n (Rearm.carrier 0 (j%58)) := by
    rw [show 58*(j/58)=29*(2*(j/58)) by omega]
    exact b.later (by omega)
  have e := g.apply v
  rw [←Ruler.add,show (Rearm.carrier 0 (j%58)).length=j%58 by simp [Rearm.carrier],
     show 58*(j/58)+j%58=j by omega] at e
  have r := e.out (by decide)
  have check : ∀i : Fin 58, tip (phaseAt converter 0 i.val) 589=turn i.val := by
    decide +kernel
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at r
  refine r.trans ((check ⟨j%58,by omega⟩).trans ?_)
  simp only [turn]
  rw [show j%58%2=j%2 by omega]

theorem opening (a : Before x n 0 (29*k)) (h : Shows (frame x (29*k)) n (stage 2)) :
    Shows (frame x (58*(k/2))) n (entry (low k)) := by
  have l := value k
  intro j e
  unfold entry at *
  by_cases v : j<29*(low k).toNat
  · rw [List.getElem_append_left (by simp [Rearm.carrier];omega)]
    simp only [Rearm.carrier,List.getElem_map,List.getElem_range]
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    exact (a _ (by omega)).trans (clock_congr (by omega))
  rw [List.getElem_append_right (by simp [Rearm.carrier];omega)]
  simp only [Rearm.carrier,List.length_map,List.length_range,List.length_append] at e ⊢
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,
    show 58*(k/2)+j=29*k+(j-29*(low k).toNat) by omega,Ruler.add]
  exact h _ (by omega)

theorem conversion (l : 2≤n) (a : Before x n 0 (29*k))
    (h : Shows (frame x (29*k)) n (stage 2)) (u : Strip x n 589 converter) :
    Output x (n+589) k := by
  have g := (quietStrip a u (j:=k/2) (by omega)).piece l (opening a h) (casesOK _)
  unfold exitWord at g
  have e : date k=58*(k/2)+age (low k) := rfl
  constructor
  · intro i d
    by_cases m : i<58*(k/2)
    · exact quietPair a u (by omega)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt m)
    have z := g r (by simp [wave];omega)
    rw [List.getElem_append_left (by simp [wave];omega)] at z
    simp only [wave,List.getElem_map,List.getElem_range] at z
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add]
    exact z.trans (by unfold turn;rw [show (58*(k/2)+r)%2=r%2 by omega])
  intro i d
  have z := g (age (low k)+i) (by simp [wave];omega)
  rw [List.getElem_append_right (by simp [wave]),Quad.Pulse.Beat.Toggle.trit,Ruler.add] at z
  simp only [wave,List.length_map,List.length_range,Nat.add_sub_cancel_left] at z
  rw [e,Ruler.add x (58*(k/2))]
  exact z

theorem convert (h : Machine x n k (source s)) :
    Output (frame x 976) (n+2019) k ∧ West (frame x 976) (n+2019)=s := by
  obtain ⟨g,v⟩ := Pilot.boosted (s:=stock s) h
  rw [Ruler.add] at v
  have u : Strip (frame x 976) (n+1430) 589 converter := by
    intro i l
    rw [g.west,stock,Rec.concat,if_pos l]
  refine ⟨conversion g.space g.live.prior v u,?_⟩
  rw [show West (frame x 976) (n+2019)=drop (West (frame x 976) (n+1430)) 589 by
    funext i;simp [West,drop,Nat.add_assoc];congr 1;omega,g.west,stock,Rec.tail]
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
