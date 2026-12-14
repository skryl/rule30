import Rule30.ForwardSliceLimit

/-!
Three exact external observers on the unchanged Queue encoding.
The right edge and site zero each permit calibration-free layer
reconstruction. A prescribed single-site walk instead reads raw
periodic copies in one pass. Each depth costs at most three samples.
Selecting the phases still uses unbounded arithmetic.
-/
namespace Rule30.ForwardSlice
open Rotor.Front.Pair.Compass
open Queue (code panel data stop)
open Pulse (Word)
open CTS (Program initial next)
open ForwardQueue (goal Within)

def alarm (size d : Nat) (y : Lane) (m : Option Nat) (t : Nat) :=
  decide (span (d+1)≤t) && trial size d (visit y) m (lag t-1)

def zero (p : Program) (y : Lane) (m : Option Nat) (t : Nat) :=
  trial p.size (data p).length (read (origin p y)) m (edge p+t)

def uprightAlarm (size d : Nat) (y : Lane) (m : Option Nat) (t : Nat) :=
  decide (d≤t) && trial size d (read (still y)) m t

theorem ready (k : Nat) : lag (span k)=k :=
  band (Nat.le_refl _) (by rw [expand];have := positive k;omega)

theorem chronological {y z : Lane} (size d : Nat) (m : Option Nat) (t : Nat)
    (h : ∀ u<t, y u=z u) : alarm size d y m t=alarm size d z m t := by
  by_cases b : span (d+1)≤t
  · have l := walk.monotone b
    rw [ready] at l
    have e : t/2≠0 := by rw [expand] at b;have := positive d;omega
    have v := (Nat.le_log2 e).mp (Nat.le_refl _)
    have u : span (lag t)≤t := by rw [span,Nat.pow_succ,lag];omega
    rw [alarm,alarm]
    congr 1
    apply trialPrefix (by omega)
    intro i a
    funext j
    have g : span (i+1)≤span (lag t) :=
      Nat.pow_le_pow_right (by decide) (by omega : i+1+1≤lag t+1)
    exact h _ (Nat.lt_of_lt_of_le (block i j).2 (Nat.le_trans g u))
  simp [alarm,b]

theorem uprightCausal {y z : Lane} (size d : Nat) (m : Option Nat) (t : Nat)
    (h : ∀ u≤t, y u=z u) :
    uprightAlarm size d y m t=uprightAlarm size d z m t := by
  by_cases e : d≤t
  · rw [uprightAlarm,uprightAlarm]
    congr 1
    exact trialPrefix e fun i l => causal i fun j a => Prod.ext rfl (h j (Nat.le_trans a l))
  simp [uprightAlarm,e]

theorem trigger (p : Program) (w : Word) (m : Option Nat) (k : Nat) :
    alarm p.size (data p).length (route ((code p).row w) (stop p)) m
      (span (depth p (3*k+2)+1))=true ↔ Within m (initial p w) k := by
  have h := (boundary p (3*k+2)).1
  unfold edge at h
  have u : span ((data p).length+1)≤span (depth p (3*k+2)+1) :=
    Nat.pow_le_pow_right (by decide) (by omega : (data p).length+1+1≤depth p (3*k+2)+1+1)
  rw [alarm,ready,Nat.add_sub_cancel,decide_eq_true u,Bool.true_and]
  exact (routed p w).byDepth m k

theorem stationaryAt (p : Program) (w : Word) (m : Option Nat) (k : Nat) :
    zero p (column ((code p).row w) 0) m (-(panel p).tap (3*k+2)).toNat=true ↔
      Within m (initial p w) k := by
  have e : edge p+(-(panel p).tap (3*k+2)).toNat=depth p (3*k+2) := by
    have a := ForwardQueue.clearance p (3*k+2)
    rw [depth,terminal]
    omega
  rw [zero,e]
  exact (static p w).byDepth m k

theorem stationaryGoal (p : Program) (w : Word) (m : Option Nat) :
    Halts next (goal m) (initial p w) ↔
      ∃ t, zero p (column ((code p).row w) 0) m t=true := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨_,(stationaryAt p w m k).mpr ⟨k,Nat.le_refl _,h⟩⟩
  rintro ⟨t,h⟩
  exact ((static p w).exact m).mpr ⟨edge p+t,h⟩

theorem edgeGoal (p : Program) (w : Word) (m : Option Nat) :
    Halts next (goal m) (initial p w) ↔ ∃ t,
      uprightAlarm p.size (data p).length (column ((code p).row w) (stop p)) m t=true := by
  constructor
  · rintro ⟨k,h⟩
    have e := (boundary p (3*k+2)).1
    unfold edge at e
    refine ⟨depth p (3*k+2),?_⟩
    rw [uprightAlarm,decide_eq_true (by omega),Bool.true_and]
    exact ((upright p w).byDepth m k).mpr ⟨k,Nat.le_refl _,h⟩
  rintro ⟨t,h⟩
  exact ((upright p w).exact m).mpr ⟨t,(Bool.and_eq_true _ _).mp h |>.2⟩

theorem directGoal (p : Program) (w : Word) (m : Option Nat) :
    Halts next (goal m) (initial p w) ↔ ∃ t,
      alarm p.size (data p).length (route ((code p).row w) (stop p)) m t=true := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨_,(trigger p w m k).mpr ⟨k,Nat.le_refl _,h⟩⟩
  rintro ⟨t,h⟩
  exact ((routed p w).exact m).mpr ⟨lag t-1,(Bool.and_eq_true _ _).mp h |>.2⟩

theorem empty (p : Program) (w : Word) :
    Halts next CTS.halted (initial p w) ↔ ∃ t,
      alarm p.size (data p).length (route ((code p).row w) (stop p)) none t=true :=
  directGoal p w none

theorem marked (p : Plan.Target) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔ ∃ t,
      alarm p.prog.size (data p.prog).length (route ((code p.prog).row w) (stop p.prog))
        (some p.mark.val) t=true := by
  rw [←directGoal]
  simp [Halts,goal,Plan.Target.marked,Fin.ext_iff]

end Rule30.ForwardSlice
