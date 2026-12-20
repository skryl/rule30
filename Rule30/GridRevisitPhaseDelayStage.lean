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

def Launched (x : Row) (j : Int) (k : Nat) (v : Program) :=
  Ahead x j 18 v ∧ Bridge.Arrival x j 18 State.low (2482*k)

variable {v : Program} {x : Row} {j : Int} {p t k m : Nat} {s : State}

theorem command (h : Launched x j k v) (m : Nat) :
    ∃ s r,Bridge.Arrival x (j-4983*↑m) (18+32*m) s r ∧
      Section.sample.On x (j-4983*↑m) (18+32*m) ∧
      r+mark s=2482*k+500+3742*m := by
  obtain ⟨a,b,e,w,_,f⟩ := Cross.lead (placed h.1 m) h.2
  rw [size] at e w f
  rw [show mark State.low=500 by rfl] at f
  exact ⟨a,b,e,w,f⟩

def edge (k m : Nat) := 2482*k+883+3742*m
def limit (m : Nat) : Int := -4983*↑m-4983

theorem guard (h : Launched x j k v) (m : Nat) (l : t≤edge k m) :
    Unary.Panel (frame x t) (j-4983*↑m-1194) (31+32*m+t) (v m) := by
  obtain ⟨s,r,a,b,d⟩ := command h m
  have e : mark s+383≤Section.sample.cost s := by cases s <;> decide
  have z := Section.pass b a (by rfl)
  have w : Section.On (.panel (v m)) x (j-4983*↑m-1194) (31+32*m) := by
    rw [show j-4983*↑m-1194=j-1194-4983*↑m by omega]
    exact (h.1.2 m).1
  apply w.wait
  intro i u
  have c := z.1 i (by unfold edge at l;omega)
  rw [show Section.sample.size=1194 by rfl,show Section.sample.advance=13 by rfl,
    show 18+32*m+13=31+32*m by omega] at c
  exact c

theorem covered (h : Launched x j k v) (m : Nat)
    (l : edge k m≤t) (z : Nat) (d : z+(t-edge k m)<horizon (v m)) :
    frame x t (j+limit m+↑z)=(Unary.body (v m) (31+32*m+t)).testBit z := by
  let u := edge k m
  let w := view (frame x u) (j+limit m)
  have a : Has w 0 3789 (Unary.body (v m) 30) := by
    intro i b
    have e := guard h m (Nat.le_refl u) i b
    have p : 31+32*m+u=30+34*(26+73*k+111*m) := by unfold u edge;omega
    rw [p,Unary.body,Nat.add_mul_mod_self_left] at e
    unfold w
    rw [view,Int.zero_add,show j+limit m=j-4983*↑m-1194-3789 by unfold limit;omega]
    exact e.symm
  have g : Safe w (horizon (v m)) (horizon (v m)) (.panel (v m)) := by
    cases q : v m <;> rw [q] at a
    · exact certificate a hold
    · exact certificate a invert
    · exact certificate a zero
    exact certificate a one
  have f := shield g (t:=t-u) (by unfold u;omega) z (by unfold u;omega)
  unfold w at f
  rw [Tap.plane,←Ruler.add,show u+(t-u)=t by unfold u;omega,view] at f
  rw [f,Unary.body,Unary.body,
    show 31+32*m+t=30+(t-u)+34*(26+73*k+111*m) by unfold u edge;unfold edge at l;omega,
    Nat.add_mul_mod_self_left]

theorem protect (h : Launched x j k v) (m : Nat) (g : m<2*k)
    (z : Nat) (l : z<3789) (e : z+t≤4983*m+4824) :
    frame x t (j+limit m+↑z)=(Unary.body (v m) (31+32*m+t)).testBit z := by
  by_cases u : t≤edge k m
  · rw [show j+limit m=j-4983*↑m-1194-3789 by unfold limit;omega]
    exact guard h m u z l
  apply covered h m (by omega)
  unfold horizon edge
  unfold edge at u
  omega

theorem Launched.stage (h : Launched x j k v) :
    ∃ s t,Bridge.Arrival x (j-9966*↑k) (18+64*k) s t ∧
      Section.sample.On x (j-9966*↑k) (18+64*k) ∧
      t+mark s=time k := by
  obtain ⟨a,b,e,w,f⟩ := command h (2*k)
  rw [show j-4983*↑(2*k:Nat)=j-9966*↑k by omega,
    show 18+32*(2*k)=18+64*k by omega] at e w
  exact ⟨a,b,e,w,by unfold time;omega⟩

theorem Launched.enter (h : Launched x j k v) :
    Unary.Live (run x (time k)) (j-694) (Unary.eval v true (2*k)) (Unary.skip v (2*k)) := by
  have a := ((h.1.wait h.2.1).rephase h.2.2.2).sample h.2.2.1
  have g := a.travel Unary.certified (2*k)
  rw [←Ruler.add,←Ruler.add,show Tap.value State.low=true by decide,
    show 2482*k+(Tap.start State.low+1+3742*(2*k))=time k by
      rw [show Tap.start State.low=499 by rfl];unfold time;omega] at g
  have w := g.physical
  rw [show j-1194-4983*↑(2*k:Nat)+↑(time k)=j-694 by unfold time;omega] at w
  exact w

theorem Launched.raw (h : Launched x j k v) :
    run x (time k) (j-175)=Unary.eval v true (2*k) := by
  have a := h.enter.1.raw
  rwa [show j-694+519=j-175 by omega] at a

end Rule30.Grid.Revisit.PhaseCounter.Delay.Scan
