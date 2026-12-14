import Rule30.CompassRun

/-!
A stationary junction on the 101-cell stock. We need a guarantee for
every intermediate tick, since a detector reads the same nine sites on
every row. Check how much of a westbound step is determined by its head.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Junction
open Ruler

private def traceCheck (s : Family) (k w v : Nat) : List Trial → Bool
  | [] => true
  | a::rest =>
    decide (Valid s a k w v) && decide (rest.length+9 ≤ k) &&
    traceCheck a.dst (k-2+a.gain) (E w) (v >>> 2) rest

private theorem traceOk {s : Family} {k w v : Nat} (ps : List Trial)
    (h : traceCheck s k w v ps=true)
    {x : Row} {j : Int} (g : Mark s k w x j) (r : Nat) (lt : r<ps.length) :
    Fits (frame x r) j (ps.length+8-r) (evolve w r) := by
  induction ps generalizing s k w v x r with
  | nil => simp at lt
  | cons a rest ih =>
    simp only [traceCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.length_cons] at lt ⊢
    cases r with
    | zero =>
      rw [origin,evolve]
      exact fun i hi => g.1 i (by omega)
    | succ r =>
      rw [Nat.add_comm r 1,add,evolve_add]
      have u := ih h.2 (h.1.1.step g).1 r (by omega)
      rw [show rest.length+1+8-(1+r)=rest.length+8-r by omega]
      exact u

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private noncomputable def trials : List Trial :=
  assembleDispatchBlock 12276929368457721174388 6 11 67874500368965083586 72
    41 0 41 6 11 67874500368965083586 60 16

def strip (r : Nat) := evolve Leg.stayLeft.seed r

theorem sectionFits {x : Row} {t : Nat} {a : Int} (h : Lane .left x t a)
    (r : Nat) (lt : r<41) : Fits (frame x r) (a-47) (49-r) (strip r) := by
  have ok : traceCheck Form.left.group 72 Leg.stayLeft.seed Leg.stayLeft.drive trials=true := by
    decide +kernel
  exact traceOk trials ok (Leg.entry (l:=.stayLeft) h) r lt

/-- Before the next 41-tick step the leftmost discrepancy has
physical coordinate at least four cells beyond the next base. -/
theorem earlyBit (r i : Nat) (hr : r<41) (hi : i<45-r) :
    (strip r).testBit i=bit (95+i+11*(↑r-41)) := by
  have check (a : Fin 41) (b : Fin 45) : b.val<45-a.val →
      (strip a.val).testBit b.val=bit (95+b.val+11*(↑a.val-41)) := by
    decide +revert +kernel
  exact check ⟨r,hr⟩ ⟨i,by omega⟩ hi

end Rule30.Rotor.Front.Pair.Compass.Junction
