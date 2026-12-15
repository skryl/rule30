import Rule30.CompassCaliperRead

/-!
The rounded width of every nonempty survivor is exactly
twice its tail scale, in ordinary cells. The heads put the
lower one on the future left edge by a bounded stretch set
by the physical program.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Caliper
open CTS (Program)
open Queue (panel data body limit budget)
open ForwardTandem (opening)
open Pulse (Word)

theorem fit (n : Nat) {w : Word} (h : w≠[]) :
    opening n w≤2^(limit (3*n) w) ∧ 2^(limit (3*n) w)<2*opening n w := by
  have a := Timed.Binary.half (3*n) w
  rw [opening]
  refine ⟨?_,Nat.lt_of_lt_of_le a (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))⟩
  have k : body w+2≤2^(3*w.length) := by
    have f := Queue.bounded w
    have g := Queue.twice w
    have : 0<w.length := by cases w <;> simp_all
    rw [show 3*w.length=3*w.length-1+1 by omega,Nat.pow_succ] at f ⊢
    omega
  rw [Queue.formula,←Nat.mul_succ,limit,Nat.pow_add]
  exact Nat.mul_le_mul_left _ k

def span (p : Program) (n : Nat) (w : Word) :=
  width p (2^(limit (3*n) w))

theorem bracket (p : Program) (n : Nat) {w : Word} (h : w≠[]) :
    width p (opening n w)≤span p n w ∧ span p n w<2*width p (opening n w) := by
  obtain ⟨a,b⟩ := fit n h
  have t : 0<(panel p).P := (panel p).e.positive _
  have l := Nat.mul_le_mul_left (panel p).P a
  have u := Nat.mul_lt_mul_of_pos_left b t
  rw [Nat.mul_left_comm] at u
  unfold span width
  omega

theorem scalePower (p : Program) (n : Nat) (w : Word) :
    ∃ k, span p n w=2^k := by
  obtain ⟨d,e⟩ := Span.speed p
  refine ⟨d+limit (3*n) w+1,?_⟩
  rw [span,width,e,←Nat.pow_add,Nat.pow_succ,Nat.mul_comm 2]

theorem placement (p : Program) (n : Nat) (w v : Word) :
    edge p (opening n (w++v))=edge p (opening n w)-↑(body v*span p n w) := by
  have h : body v*span p n w=2*budget (data p).length (2^(limit (3*n) w)*body v) := by
    change body v*(2*((panel p).P*2^(limit (3*n) w)))=
      2*((panel p).P*(2^(limit (3*n) w)*body v))
    ac_rfl
  rw [←ForwardTandem.added,stride,h];omega

theorem aim (p : Program) (n : Nat) {w : Word} (h : w≠[]) (v : Word) :
    let x := deck p (opening n w)
    Station x.row x.lower (body v) (edge p (opening n (w++v))) := by
  have z := bracket p n h
  have r := (high p (show 0<opening n w from Nat.add_pos_left (Queue.range ..).1 _)).1
  rw [placement]
  exact station (leftmost p _) rfl (scalePower p n w) z.1 z.2
    (by dsimp [deck,holding];omega) (Queue.twice v)

end Rule30.Rotor.Front.Pair.Compass.Caliper
