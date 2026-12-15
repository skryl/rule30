import Rule30.MotorProgramCascadeOrbit

/-! Follow the same physical row from the first result to the alarm.
Escape times vary, so the proof checks an interval of even words before
using the invariant residue. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program.Cascade
open Signal (heard matchAt)

private theorem off {w : Nat} (h : w%2=0) : trigger w=false := by
  unfold trigger
  exact decide_eq_false (by omega)

private theorem silent {a : Mask} {z w k : Nat} (h : Fits a (151+12*k) z w)
    (ok : evenUntil z k=true) : ¬Halts advance done w := by
  induction k generalizing z w with
  | zero =>
    have e : w%4=2 := h.uniform (k:=0) (n:=2) (a:=2) (by decide) (beq_iff_eq.mp ok)
    exact escape e
  | succ k ih =>
    rw [evenUntil,Bool.and_eq_true,beq_iff_eq] at ok
    have low : w%2=0 := h.uniform (by omega) ok.1
    rintro ⟨i,hit⟩
    cases i with
    | zero =>
      change trigger w=true at hit
      rw [off low] at hit
      contradiction
    | succ i => exact ih ((h.trim (k:=151+12*k+12) (by omega)).advance) ok.2 ⟨_,hit⟩

private theorem last (w n : Nat) : word w (n+1)=advance (word w n) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => exact ih (advance w)

private theorem finalSilent {a : Mask} {z w : Nat} (h : Fits a 211 z w)
    (bit : w.testBit 0=false) (ok : evenUntil (moveWord z) 4=true) :
    ¬Halts advance done w := by
  have low : w%2^1=0%2^1 := by
    apply bits_mod
    intro i hi
    rw [show i=0 by omega,bit]
    decide
  rintro ⟨(_|k),hit⟩
  · change trigger w=true at hit
    rw [off low] at hit
    contradiction
  exact silent (k:=4) h.advance ok ⟨k,hit⟩

variable (m : Table) (j : Pair) (c : Bool) (u : Nat) (e : Bool)

theorem live14 : live (register m j c u e) 14 := by
  intro i hi
  by_cases lt : i<13
  · exact live13 m j c u e i lt
  have h : Fits (slot m j c) 223 (limit e) (word (register m j c u e) 13) :=
    (stored m j c u e).travel (k:=13)
  have low : word (register m j c u e) 13%2=0 :=
    h.uniform (by decide) (certificate e).even
  rw [show i=13 by omega]
  exact fun hit => Bool.false_ne_true ((off low).symm.trans hit)

theorem incoming : Ready (run (checkpoint m j c u e) 154) 68
    (word (register m j c u e) 14) :=
  ((ready m j c u e).passes (by decide) (live14 m j c u e)).1

theorem final_bits : Fits (slot m j c) 211 (endWord e) (word (register m j c u e) 14) := by
  have h := (stored m j c u e).travel (k:=13) (n:=223)
  rw [show (14:Nat)=13+1 by decide,last]
  exact h.advance

theorem trace (k : Nat) (le : k≤308) :
    run (run (checkpoint m j c u e) 154) k 0 =
      (if result m j c e then highTrace else lowTrace).testBit k := by
  have h := covers (final_bits m j c u e) (incoming m j c u e)
  rw [←h.column le,(certificate e).column,paint_bit _ (by omega),products,across_bit]

private theorem first :
    let x := checkpoint m j c u e
    (matchAt x 451 ↔ result m j c e=true) ∧ ∀ t<451, ¬matchAt x t := by
  dsimp only
  constructor
  · rw [show (451:Nat)=154+297 by decide,Signal.delay,matchAt,
      trace _ _ _ _ _ _ (by decide),trace _ _ _ _ _ _ (by decide),
      trace _ _ _ _ _ _ (by decide)]
    cases result m j c e <;> decide +kernel
  intro t lt hit
  have ge := Signal.afterDecision (ready m j c u e) (by decide) (live14 m j c u e) hit
  rw [show t=154+(t-154) by omega,Signal.delay,matchAt,
    trace _ _ _ _ _ _ (by omega),trace _ _ _ _ _ _ (by omega),
    trace _ _ _ _ _ _ (by omega)] at hit
  exact before (result m j c e) ⟨t-154,by omega⟩ hit

private theorem response : heard (checkpoint m j c u e) ↔ result m j c e=true := by
  constructor
  · rintro ⟨t,hit⟩
    have ge := Signal.afterDecision (ready m j c u e) (by decide) (live14 m j c u e) hit
    rw [show t=154+(t-154) by omega,Signal.delay] at hit
    have halt := (Signal.exactSignal (incoming m j c u e) (by decide)).mp ⟨_,hit⟩
    cases h : result m j c e with
    | true => rfl
    | false =>
      have f := final_bits m j c u e
      have bit := single f (by decide) (certificate e).direction
      rw [products,across_bit,h] at bit
      exact False.elim (finalSilent f bit (certificate e).noTurn halt)
  exact fun high => ⟨_,(first m j c u e).1.mpr high⟩

def sample (t : Nat) :=
  if t<385 then run (launch m j c u) t 0 else run (checkpoint m j c u e) (t-385) 0

def event (t : Nat) :=
  let s := sample m j c u e
  s t=true ∧ s (t+1)=false ∧ s (t+11)=false

/-- First completion at tick 847, or silence for all time, including
windows that straddle an optional intervention at tick 385. -/
theorem alarm :
    (event m j c u e 836 ↔ result m j c e=true) ∧
    (∀ t<836, ¬event m j c u e t) ∧
    ((∃ t, event m j c u e t) ↔ result m j c e=true) := by
  have early (k : Nat) (le : k≤395) :
      sample m j c u e k=run (launch m j c u) k 0 := by
    rw [sample]
    split
    · rfl
    rename_i h
    conv => rhs; rw [show k=385+(k-385) by omega,run_add]
    apply light_cone
    intro p _ hp
    rw [checkpoint,flipAt,decide_eq_false (show ¬p=155 by omega),Bool.and_false,Bool.xor_false]
  have prior (t : Nat) (lt : t<385) : ¬event m j c u e t := by
    intro hit
    unfold event at hit
    dsimp only at hit
    rw [early t (by omega),early (t+1) (by omega),early (t+11) (by omega)] at hit
    have ge := Signal.afterDecision (t:=t) (prepared 19 _) (by decide) (live35 m j c u) hit
    omega
  have late (t : Nat) (ge : 385≤t) :
      event m j c u e t ↔ matchAt (checkpoint m j c u e) (t-385) := by
    simp only [event,sample,if_neg (by omega : ¬t<385),if_neg (by omega : ¬t+1<385),
      if_neg (by omega : ¬t+11<385),show t+1-385=t-385+1 by omega,
      show t+11-385=t-385+11 by omega,matchAt]
  have ok := (late 836 (by decide)).trans (first m j c u e).1
  refine ⟨ok,?_,?_,fun high => ⟨836,ok.mpr high⟩⟩
  · intro t lt
    by_cases ge : 385≤t
    · rw [late t ge]
      exact (first m j c u e).2 _ (by omega)
    exact prior t (by omega)
  rintro ⟨t,hit⟩
  have ge : 385≤t := Nat.le_of_not_gt (fun lt => prior t lt hit)
  exact (response m j c u e).mp ⟨_,(late t ge).mp hit⟩

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program.Cascade
