import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanRace

/-! Exact first-hit timing on a stationary receiver. The
comparison with the silent copy covers every tick before the selected
cell, including those between the nominal gate observations. -/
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
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile

open Rearm (West)

variable {x y : Row} {v : Cells} {t j i k n : Nat}

theorem Fresh.equal (g : Fresh x 2 v) (h : Fresh y 2 v) : West x 2=West y 2 := by
  funext r
  let z := r/3741
  let a := r%3741
  have e := (g z a (by unfold a;omega)).trans (h z a (by unfold a;omega)).symm
  change x (-↑(2+3741*z+a:Nat))=y (-↑(2+3741*z+a:Nat)) at e
  rw [show 2+3741*z+a=2+r by unfold z a;omega] at e
  exact e

theorem Stock.silent (g : Stock x n v) (q : Quiet x n 0) (i : Nat) :
    Quiet x (n+3741*i) 0 := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (pass _).silent (g i) ih

theorem space (v : Cells) (e : i<j) : address v i+37≤address v j := by
  cases j with
  | zero => omega
  | succ j =>
    have q : address v i≤address v j := by
      by_cases f : i=j
      · exact Nat.le_of_eq (congrArg (address v) f)
      exact Nat.le_of_lt (ordered _ (by omega))
    rw [address]
    cases v j <;> simp <;> omega

theorem Fresh.before (g : Fresh x 2 v) (h : Fresh y 2 v) (q : Quiet y 2 23)
    (a : Arrival x 2 23 (6+29*address v j)) (e : t<date j) :
    ¬fires (run x t) := by
  have b : Before x 2 23 6 := fun i l => a.prior i (by omega)
  have u := startTogether (g.equal h) (by decide) b q
  rw [located]
  by_cases c : t≤6
  · exact u.transfer (h.absent q _ t (by omega)) (by omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6≤t)
  let i := (s+473)/3741
  let r := (s+473)%3741
  let n := 2+3741*i
  have d : 6+s+469=n+r := by unfold n i r;omega
  have old : Arrival (frame x 6) 2 0 (29*address v j) := Rearm.ready a
  have cold : Quiet (frame y 6) 2 0 := by
    intro m
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    exact (q _).trans (clock_congr (by omega))
  have w := g.boot b
  have f := h.boot (fun m _ => q m)
  have a' : Race (frame x 6) (frame y 6) n (address v j+lag v i) (v i) :=
    ⟨by unfold n;omega,farther (u 6 (by decide)) (by unfold n;omega),w i,
      w.move (by decide) old i,f.silent cold i⟩
  have y' := h.absent q (n+r) (6+s) (by unfold n;omega)
  rw [Ruler.add] at y'
  rw [Ruler.add,d]
  have p : r<3741 := by unfold r;omega
  have z := balance v i
  unfold date at e
  by_cases l : i=j
  · have m : address v i=address v j := by rw [l]
    exact a'.before y' (by unfold n at d;omega) (by unfold n at d;omega)
  have z' := space v (show i<j by unfold n at d;omega)
  exact a'.earlier y' p (by unfold n at d;omega)

def first (x : Row) (t : Nat) := fires (run x t) ∧ ∀i<t,¬fires (run x i)

theorem Fresh.first (g : Fresh x 2 v) (h : Fresh y 2 v) (q : Quiet y 2 23)
    (a : Arrival x 2 23 (6+29*address v j)) :
    first x (date j) ↔ v j=true := by
  exact ⟨fun b => (g.select a).2.mp b.1,fun b =>
    ⟨(g.select a).2.mpr b,fun _ l => g.before h q a l⟩⟩

namespace Board

theorem onset (w : List Bool) :
    first (board w true) (date (count w)) :=
  ((stocked _ _ _).first (stocked _ _ _) (quiet ordinary (length w)) (ready w)).mpr rfl

theorem exactly (w : List Bool) (b : Bool) (t : Nat) :
    first (board w b) t ↔ b=true ∧ t=date (count w) := by
  constructor
  · intro h
    have y := (receiver w b).mp ⟨_,h.1⟩
    subst b
    refine ⟨rfl,?_⟩
    have g := onset w
    by_cases e : t=date (count w)
    · exact e
    by_cases u : t<date (count w)
    · exact (g.2 _ u h.1).elim
    exact (h.2 _ (by omega) g.1).elim
  rintro ⟨rfl,rfl⟩
  exact onset w

end Board

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile
end Rule30.LampStop.Carrier29.Rim
