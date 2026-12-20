import Rule30.GridRevisitClockRailCapCheck

/-!
The finite closing interval suffices. The western half-line is a
checkerboard after 232 ordinary updates, and it stays so forever.
-/
namespace Rule30.Grid.Revisit.ClockRail.Cap
open HiddenTile (Strip tick)
open Plan.Packed (ones ones_bit)
open HiddenTile.Restart (Past Bar)
open Wide (rings)
set_option maxHeartbeats 6500000
set_option maxRecDepth 8500
set_option exponentiation.threshold 1500

def last (w : Nat) (t : Nat) (x : Row) :=
  Strip x (-928-↑t) (929+2*t) w

variable {x : Row} {t w : Nat}

theorem step (h : last w (t+1) x) : last (tick w) t (run x 1) := by
  intro i l
  rw [run,run,Rule30.step,HiddenTile.tick_bit,
    show -928-↑t+↑i-1= -928-↑(t+1:Nat)+(↑i:Int) by omega,
    show -928-↑t+↑i+1= -928-↑(t+1:Nat)+(↑(i+2:Nat):Int) by omega,
    show -928-↑t+↑i= -928-↑(t+1:Nat)+(↑(i+1:Nat):Int) by omega,
    h i (by omega),h (i+1) (by omega),h (i+2) (by omega)]

theorem safe (h : last w (t+1) x) (e : clear (w >>> (697+t)) 218 true=true) :
    ¬rings x := by
  rintro ⟨q,u,z⟩
  apply excludes e (show 217-q<218 by omega)
  intro i l
  rw [Nat.testBit_shiftRight,←h _ (by omega),
    show -928-↑(t+1:Nat)+↑(697+t+(217-q+i):Nat)= -↑q-(↑(15-i:Nat):Int) by omega]
  exact z _ (by omega)

theorem restore (h : last w t x) (e : check w t=true) :
    (∀r,r<t → ¬rings (run x r)) ∧ Strip (run x t) (-928) 929 endWord := by
  induction t generalizing w x with
  | zero =>
    refine ⟨by omega,?_⟩
    rw [check,beq_iff_eq] at e
    rw [run]
    exact Strip.trim h (by omega) e
  | succ t ih =>
    rw [check,Bool.and_eq_true] at e
    obtain ⟨a,u⟩ := ih (step h) e.2
    constructor
    · intro r l
      cases r with
      | zero => exact safe h e.1
      | succ r =>
        rw [Nat.add_comm r,run_add]
        exact a r (by omega)
    rw [Nat.add_comm t,run_add]
    exact u

theorem permanent {y : Row} (p : Past y 1) (n : Nat) : ¬rings (run y n) := by
  have c (i : Int) (l : i≤0) : run y n i=decide (i%2=0) := by
    have b : Bar y 0 (i-↑n) 0 := fun j _ a=>p j (by omega)
    simpa only [Nat.zero_add] using b.move (by decide) n i (by omega) l
  rintro ⟨q,l,h⟩
  have a := h 0 (by decide)
  have b := h 2 (by decide)
  rw [c _ (by omega)] at a b
  rw [show (-↑q-↑(2:Nat):Int)%2=(-↑q-↑(0:Nat):Int)%2 by omega,a] at b
  exact (by decide : face 0≠face 2) b

theorem finished (h : Strip x (-1160) 1393 stamp) (p : Past x (-927)) (t : Nat) :
    ¬rings (run x t) := by
  have a : last stamp 232 x := h
  obtain ⟨z,y⟩ := restore a verified
  by_cases u : t<232
  · exact z t u
  have w : Past (run x 232) 1 := by
    intro i hi
    by_cases v : -928≤i
    · have e := y (i+928).toNat (by omega)
      rw [show -928+↑(i+928).toNat=i by omega] at e
      rw [e,wall ⟨(i+928).toNat,by omega⟩]
      simp only [show (i+928).toNat%2=0 ↔ i%2=0 by omega]
    have b : Bar x 0 (i-232) (-928) := fun j _ l=>p j (by omega)
    exact b.move (by decide) 232 i (by omega) (by omega)
  rw [show t=232+(t-232) by omega, run_add]
  exact permanent w _

end Rule30.Grid.Revisit.ClockRail.Cap
