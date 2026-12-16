import Rule30.CopperGuardConePulse
import Rule30.DoubleRelayBobbinTrackTimingPhase
/-!
The detector may use a different station, period, patch and lag on
each input. Supplying these effectively together with universal early
responsiveness would give a terminating halting test for the fixed
Track compiler. None of the tests needs to evaluate the receiver.
-/
namespace Rule30.Copper.GuardCone
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age elapsed)
open Queue.Flare.Focus.Path (state live)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Timing (ten)
variable {c : Clock} {a i : Int} {d lead extra : Nat} {P w : Word}

def Influence (c : Clock) (i : Int) (r n t : Nat) : Prop :=
  ∃ (y : Row) (k : Int), k≤i ∧ (∀l<spot c r n,run c.x (c.P*n) l=y l) ∧
    run (run c.x (c.P*n)) t k≠run y t k

def Prompt (c : Clock) (i : Int) (extra : Nat) (P w : Word) : Prop :=
  ∃ j r t, state (Shape.table P) w j=pulse P ∧ r≤j+8 ∧
    c.P*elapsed (Shape.table P) w j+t≤c.P*elapsed (Shape.table P) w (j+9)+extra ∧
    Influence c i r (elapsed (Shape.table P) w j) t

def Quick (c : Clock) (i : Int) (P w : Word) : Prop :=
  ∃ j t, live (Shape.table P) w j ∧ (state (Shape.table P) w j).tape=ten ∧
    2053*t≤2048*(c.P*elapsed (Shape.table P) w j) ∧
    Influence c i (j+1) (elapsed (Shape.table P) w j) t

theorem budget_mono {k : Int} (h : k≤i) : budget c a d k≤budget c a d i := by
  unfold budget room
  omega

theorem log_mono {k n : Nat} (h : k≤n) : k.log2≤n.log2 := by
  by_cases l : k=0
  · rw [l];exact Nat.le_trans (Nat.log2_le_self 0) (Nat.zero_le _)
  exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le l) h)

theorem West.promptBound (h : West c.x a d) (hp : 0<P.length) (e : c.E=age 0 w)
    (g : Prompt c i extra P w) :
    stop (Shape.table P) w ((budget c a d i+extra).log2+10)=true := by
  obtain ⟨j,r,t,q,b,u,y,k,z,l,v⟩ := g
  have s := h.pulse hp q e b u l v
  have m : budget c a d k≤budget c a d i := budget_mono z
  have f := Nat.le_mul_of_pos_left (2^j) c.positive
  have p : j≤(budget c a d i+extra).log2 :=
    (Nat.le_log2 (by have := Nat.two_pow_pos j;omega)).mpr (by omega)
  rw [stop,decide_eq_true_eq]
  exact (pulseLive hp q _).mpr (by omega)

theorem West.quickBound (h : West c.x a d) (e : c.E=age 0 w)
    (g : Quick c i P w) :
    ∃j, j≤(2053*budget c a d i).log2 ∧ (state (Shape.table P) w j).tape=ten := by
  obtain ⟨j,t,o,q,v,y,k,z,l,r⟩ := g
  have b := (Queue.Binary.reaches e o).2.1
  rw [q] at b
  have u := h.short b l r v
  exact ⟨j,Nat.le_trans u (log_mono (Nat.mul_le_mul_left _ (budget_mono z))),q⟩

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem West.fixed (h : West c.x a d) (e : c.E=age 0 (Fixed.input p s))
    (g : Halts (Two.step p) (Two.stopped p) s →
      Near c Fixed.source (Fixed.input p s) i lead) :
    stop Fixed.source (Fixed.input p s) (horizon c a d i+lead)=true ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (h.terminal e (fun z => g ((Fixed.correct p s).mp z))).trans (Fixed.correct p s)

theorem West.prompt (h : West c.x a d) (e : c.E=age 0 (Fixed.input p s))
    (g : Halts (Two.step p) (Two.stopped p) s →
      Prompt c i extra Fixed.P (Fixed.input p s)) :
    stop Fixed.source (Fixed.input p s) ((budget c a d i+extra).log2+10)=true ↔
      Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rw [stop,decide_eq_true_eq]
    exact fun q => (Fixed.correct p s).mp ⟨_,q⟩
  exact fun q => h.promptBound (List.length_pos_iff.mpr Fixed.nonempty) e (g q)

theorem West.quick (h : West c.x a d) (e : c.E=age 0 (Fixed.input p s))
    (g : Halts (Two.step p) (Two.stopped p) s →
      Quick c i Fixed.P (Fixed.input p s)) :
    stop Fixed.source (Fixed.input p s) ((2053*budget c a d i).log2+30)=true ↔
      Halts (Two.step p) (Two.stopped p) s := by
  rw [stop,decide_eq_true_eq]
  constructor
  · exact fun q => (Fixed.correct p s).mp ⟨_,q⟩
  intro q
  obtain ⟨j,u,b⟩ := h.quickBound e (g q)
  have v := (Timing.pair Fixed.P (Fixed.raw p s) j).mp b
  have hp := List.length_pos_iff.mpr Fixed.nonempty
  rcases v with z|z
  · exact ((pulse_ends hp).earlier (j:=j) z (by decide) _).mpr (by omega)
  have t : Ends (Timing.warning Fixed.P) 30 := Timing.warn30 _ hp
  exact (t.earlier (j:=j) z (by decide) _).mpr (by omega)

end Rule30.Copper.GuardCone
