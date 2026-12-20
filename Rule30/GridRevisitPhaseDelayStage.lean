import Rule30.GridRevisitPhaseDelayScanCheck

/-!
At all ordinary moments before its pulse a read section is on the
idle clock. Even after a pulse enters an instruction plate, its front
initially leaves the western cells on this same clock.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Scan
open HiddenFollow.Phase
open HiddenTile (Strip)
open HiddenTile.Fir (view)
open Packet (Has)
open Ruler (frame)
open Unary (Op Program Ahead)
open Tally (Placed Section mark)

variable {x : Row} {j : Int} {p t k m : Nat} {s : State}

theorem command (h : In x j k) (m : Nat) :
    ∃ s r,Bridge.Arrival x (j-4983*↑m) (18+32*m) s r ∧
      Section.sample.On x (j-4983*↑m) (18+32*m) ∧
      r+mark s=2482*k+500+3742*m := by
  obtain ⟨a,b,e,w,_,f⟩ := Cross.lead (placed h.1 m) h.2
  rw [size] at e w f
  rw [show mark State.low=500 by rfl] at f
  exact ⟨a,b,e,w,f⟩

def edge (k m : Nat) := 2482*k+883+3742*m
def limit (m : Nat) : Int := -4983*↑m-4983

theorem guard (h : In x j k) (m : Nat) (l : t≤edge k m) :
    Unary.Panel (frame x t) (j-4983*↑m-1194) (31+32*m+t) (loop m) := by
  obtain ⟨s,r,a,b,d⟩ := command h m
  have e : mark s+383≤Section.sample.cost s := by cases s <;> decide
  have z := Section.pass b a (by rfl)
  have w : Section.On (.panel (loop m)) x (j-4983*↑m-1194) (31+32*m) := by
    rw [show j-4983*↑m-1194=j-1194-4983*↑m by omega]
    exact (h.1.2 m).1
  apply w.wait
  intro i u
  have c := z.1 i (by unfold edge at l;omega)
  rw [show Section.sample.size=1194 by rfl,show Section.sample.advance=13 by rfl,
    show 18+32*m+13=31+32*m by omega] at c
  exact c

theorem covered (h : In x j k) (m : Nat) (op : loop m=.hold ∨ loop m=.invert)
    (l : edge k m≤t) (z : Nat) (d : z+(t-edge k m)<horizon (loop m)) :
    frame x t (j+limit m+↑z)=(Unary.body (loop m) (31+32*m+t)).testBit z := by
  let u := edge k m
  let w := view (frame x u) (j+limit m)
  have a : Has w 0 3789 (Unary.body (loop m) 30) := by
    intro i b
    have e := guard h m (Nat.le_refl u) i b
    have p : 31+32*m+u=30+34*(26+73*k+111*m) := by unfold u edge;omega
    rw [p,Unary.body,Nat.add_mul_mod_self_left] at e
    unfold w
    rw [view,Int.zero_add,show j+limit m=j-4983*↑m-1194-3789 by unfold limit;omega]
    exact e.symm
  have g : Safe w (horizon (loop m)) (horizon (loop m)) (.panel (loop m)) := by
    rcases op with q|q
    · rw [q] at a ⊢
      exact certificate a hold
    rw [q] at a ⊢
    exact certificate a invert
  have f := shield g (t:=t-u) (by unfold u;omega) z (by unfold u;omega)
  unfold w at f
  rw [Tap.plane,←Ruler.add,show u+(t-u)=t by unfold u;omega,view] at f
  rw [f,Unary.body,Unary.body,
    show 31+32*m+t=30+(t-u)+34*(26+73*k+111*m) by unfold u edge;unfold edge at l;omega,
    Nat.add_mul_mod_self_left]

theorem protect (h : In x j k) (m : Nat) (g : m<2*k)
    (z : Nat) (l : z<3789) (e : z+t≤4983*m+4824) :
    frame x t (j+limit m+↑z)=(Unary.body (loop m) (31+32*m+t)).testBit z := by
  by_cases u : t≤edge k m
  · rw [show j+limit m=j-4983*↑m-1194-3789 by unfold limit;omega]
    exact guard h m u z l
  have o : loop m=.hold ∨ loop m=.invert := by unfold loop;split <;> simp
  apply covered h m o (by omega)
  unfold horizon loop edge
  unfold edge at u
  split <;> simp only [if_true,if_false,reduceCtorEq] <;> omega

end Rule30.Grid.Revisit.PhaseCounter.Delay.Scan
