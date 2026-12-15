import Rule30.DoubleLiveRouteBouncePC
import Rule30.DoubleLiveRouteDrain

/-!
One actual Rule 30 trajectory realizes the seven-instruction program.
The physical PC and a single operand probe select every successor and
its positive duration. All intervening physical ticks are silent.
-/
namespace Rule30.Two.Bounce
open Double.Live
open Drain (ys)

variable {s : Config PC} {z : Row} {i j : Nat}

private theorem end_gate (h : Ready 0 0 z) : Empty 0 (run z 384) := by
  obtain ⟨f,_,h,_⟩ := h
  have a : drop (ys 0) 6=fun _ => false := by funext k;exact decide_eq_false (by omega)
  have g := h.after 6
  rw [skip,a] at g
  exact ⟨f-1,g⟩

private theorem end_extra (h : Ready (i+1) 1 z) : Empty i (run z 256) := by
  obtain ⟨f,_,h,_⟩ := h
  have a : drop (ys 1) 4=fun _ => false := by funext k;exact decide_eq_false (by omega)
  have g := h.after 4
  rw [lower,a] at g
  exact ⟨f,g⟩

private theorem sink_more (h : Empty (i+1) z) : Empty i (run z 256) := by
  obtain ⟨f,h⟩ := h
  have g := h.after 4
  rw [lower] at g
  exact ⟨f,g⟩

private theorem sink_zero (h : Empty 0 z) : Empty 0 (run z 384) := by
  obtain ⟨f,h⟩ := h
  have g := h.after 6
  rw [skip] at g
  exact ⟨f-1,g⟩

def Next (s : Config PC) (z : Row) (u : PC × Nat) :=
  u.1=(step program s).pc ∧ 0<u.2 ∧
  Rel (step program s) (run z u.2) ∧
  ∀ t<u.2, ¬(detector false).fires (run z t)

private theorem loop_step (h : Ready i j z) :
    Next ⟨.loop,i,j⟩ z (follow .loop (more .loop z)) := by
  simp only [more,h.y,follow]
  cases j with
  | zero => exact ⟨rfl,by decide,.gate h,fun t l => h.quiet t (by change t<122 at l;omega)⟩
  | succ j =>
    rw [decide_eq_true (Nat.zero_lt_succ j)]
    exact ⟨rfl,by decide,.test h,fun t l => h.quiet t (by change t<122 at l;omega)⟩

private theorem test_step (h : Ready i (j+1) z) :
    Next ⟨.test,i,j⟩ (run z 122) (follow .test (more .test (run z 122))) := by
  have quiet (t : Nat) (l : t<6) : ¬(detector false).fires (run z (122+t)) := by
    exact h.quiet _ (by omega)
  simp only [more,h.x,follow,Next,← run_add]
  cases i with
  | zero =>
    refine ⟨rfl,by decide,.inc h,?_⟩
    exact fun t l => quiet t (by change t<1 at l;omega)
  | succ i =>
    rw [decide_eq_true (Nat.zero_lt_succ i)]
    exact ⟨rfl,by decide,.extra h,quiet⟩

private theorem gate_step (h : Ready i 0 z) :
    Next ⟨.gate,i,0⟩ (run z 122) (follow .gate (more .gate (run z 122))) := by
  simp only [more,h.x,follow,Next,← run_add]
  cases i with
  | zero =>
    refine ⟨rfl,by decide,.sink (end_gate h),?_⟩
    intro t l
    change t<262 at l
    rw [h.fires,accept];omega
  | succ i =>
    rw [decide_eq_true (Nat.zero_lt_succ i)]
    refine ⟨rfl,by decide,.stop h,?_⟩
    intro t l
    change t<1 at l
    exact h.quiet _ (by omega)

private theorem extra_step (h : Ready (i+1) (j+1) z) :
    Next ⟨.extra,i,j⟩ (run z 128) (follow .extra (more .extra (run z 128))) := by
  have quiet (t : Nat) (l : t<128) : ¬(detector false).fires (run z (128+t)) := by
    rw [h.fires,accept];omega
  simp only [more,h.extra,follow,Next,← run_add]
  cases j with
  | zero => exact ⟨rfl,by decide,.sink (end_extra h),quiet⟩
  | succ j =>
    rw [decide_eq_true (Nat.zero_lt_succ j)]
    exact ⟨rfl,by decide,.loop (debit h),quiet⟩

private theorem inc_step (h : Ready 0 (j+1) z) :
    Next ⟨.inc,0,j⟩ (run z 123) (follow .inc (more .inc (run z 123))) := by
  simp only [more,follow,Next,← run_add]
  refine ⟨rfl,by decide,.loop (credit h),?_⟩
  intro t l
  exact h.quiet _ (by omega)

private theorem sink_step (h : Empty i z) :
    Next ⟨.sink,i,0⟩ z (follow .sink (more .sink z)) := by
  simp only [more,h.x,follow]
  cases i with
  | zero => exact ⟨rfl,by decide,.sink (sink_zero h),fun t _ => h.quiet t⟩
  | succ i =>
    rw [decide_eq_true (Nat.zero_lt_succ i)]
    exact ⟨rfl,by decide,.sink (sink_more h),fun t _ => h.quiet t⟩

/-- No instruction history, instruction count or phase input is
needed by the observer. -/
theorem instruction (h : Rel s z) (l : ¬stopped program s) : Next s z (cue z) := by
  rw [cue,label h]
  cases h with
  | loop h => exact loop_step h
  | test h => exact test_step h
  | gate h => exact gate_step h
  | extra h => exact extra_step h
  | inc h => exact inc_step h
  | sink h => exact sink_step h
  | stop => exact False.elim (l rfl)

def simulation : Realizes program (detector false) where
  Rel := Rel
  finish h g := ⟨0,(signal h).mpr g⟩
  advance h g := ⟨_,(instruction h g).2⟩

/-- A list of independent unary inputs. The order of the letters is
irrelevant. The right half is free apart from the initial PC bit. -/
def load (w : Nat) (u : List Bool) := job (u.count true) (u.count false) w
def encoder (w : Nat) := encoding (load w)

theorem initial (i j w : Nat) : Ready i j ((encoder w).row (Drain.input i j)) := by
  have e : load w (Drain.input i j)=job i j w := by simp [load,Drain.input,List.count_replicate]
  rw [encoder,encoded,e]
  refine ⟨j+1,by omega,fits_seed _ _ _,?_⟩
  change seed (xs i (j+1)) (ys j) (w ||| 1) (1+↑(0:Nat))=true
  rw [seed_right,Nat.testBit_or];simp

theorem valid (i j w : Nat) :
    simulation.Rel ⟨.loop,i,j⟩ ((encoder w).row (Drain.input i j)) := .loop (initial i j w)

theorem classification (i j : Nat) :
    Halts (step program) (stopped program) ⟨.loop,i,j⟩ ↔ accept i j := by
  rw [simulation.correct (valid i j 0),Detector.eventually]
  simp only [(initial i j 0).fires]
  exact ⟨fun ⟨_,_,a⟩ => a,fun a => ⟨_,rfl,a⟩⟩

end Rule30.Two.Bounce
