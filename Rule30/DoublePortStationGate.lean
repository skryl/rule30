import Rule30.DoublePortStation
import Rule30.DoublePortTimerGate

/-!
Ten ticks before the signed reader's first alias, an additional
three-input gate can write either OR or NOR into site one. The
stationary suppressor still has the same value at every command
date. The activated gate changes no cell of the moving reader.
-/
namespace Rule30.Double.Depth.Signed.Station
open Ruler Plan.Pinned
open Mask (Table)

variable (m : Table) (s : State)

/-- The signals meet ten ticks before a command boundary. -/
def half := 32*(horizon (anchor m s)-back m s)-5

theorem timing : 0<half m s ∧ 2*half m s+10=gap m s := by
  have a := long (anchor m s)
  have b := back_short m s
  unfold half gap
  omega

variable (g p q : Bool)

/-- The three programmable sites are −2d, 2d+1 and 2d+2. -/
def panel : Row := fun i =>
  let a := (↑(2*half m s:Nat):Int)
  if i= -a then g else if i≤a then Timer.stripe (-a) i
  else if i=a+1 then p else if i=a+2 then q else world m s i

theorem inputs : Timer.Inputs (panel m s g p q) (half m s) g p q := by
  constructor
  · rw [panel,if_pos rfl]
  · intro i l u
    rw [panel,if_neg (by omega),if_pos u,Timer.stripe,decide_eq_false (by omega)]
  · rw [panel,if_neg (by omega),if_neg (by omega),if_pos rfl]
  rw [panel,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]

theorem write :
    let t := 2*half m s
    let x := panel m s g p q
    run x t 0=g ∧ run x t 1=p ∧ run x t 2=(p || q) ∧
    run x (t+1) 1=(g ^^ (p || q)) :=
  (inputs m s g p q).collision (timing m s).1

private theorem on (t : Nat) (l : 2*half m s≤t) :
    run (panel m s true p q) t 0=true := by
  have a : ∀ j≤(↑(2*half m s:Nat):Int),
      panel m s true p q j=Timer.stripe (-↑(2*half m s:Nat)) j := by
    intro j u
    rw [panel]
    split
    · rename_i e
      rw [e,Timer.stripe,decide_eq_true (by omega)]
    rfl
  rw [Timer.signal a,decide_eq_true l]

/-- With the control cleared, the alternating exterior ends two
cells earlier. After 2d ticks it has pinned site −2. -/
private theorem off :
    Held (run (panel m s false p q) (2*half m s)) (-2) := by
  let d := half m s
  let x := panel m s false p q
  have e (i : Int) (l : i≤(↑(2*d:Nat):Int)) :
      x i=Timer.stripe (-↑(2*d:Nat)-2) i := by
    change i≤(↑(2*half m s:Nat):Int) at l
    unfold x d
    rw [panel]
    split
    · rename_i u
      rw [Timer.stripe,decide_eq_false (by omega)]
    rename_i u
    rw [Timer.stripe,Timer.stripe]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  have a (i : Int) (l : i≤ -2) : run x (2*d) i=Timer.stripe (-2) i := by
    have t : run x (2*d) i=run (Timer.stripe (-↑(2*d:Nat)-2)) (2*d) i :=
      light_cone (fun j _ b => e j (by omega))
    rw [t,Timer.stripe_after,show -(↑(2*d:Nat):Int)-2+2*d= -2 by omega]
  apply pin_of_alternating
  change Alternating (run x (2*d)) (-2)
  refine ⟨by rw [a _ (by omega)];rfl,?_⟩
  intro j l
  rw [a _ (by omega),a _ l,Timer.stripe,Timer.stripe]
  by_cases b : (-2-j)%2=0
  · rw [decide_eq_false (by omega),decide_eq_true (by omega)];rfl
  rw [decide_eq_true (by omega),decide_eq_false (by omega)];rfl

theorem panel_gate (n : Nat) :
    run (panel m s g p q) (64*n) 0=run (world m s) (64*n) 0 := by
  have a := timing m s
  rw [signal]
  by_cases l : gap m s≤64*n
  · rw [decide_eq_true l]
    cases g
    · have h := spread (off m s p q) 1 (64*n-(2*half m s+9))
      rw [← run_add,← run_add,← Nat.add_assoc,show 2*half m s+9*1+(64*n-(2*half m s+9))=64*n by omega] at h
      exact h
    exact on m s p q _ (by omega)
  rw [decide_eq_false l]
  unfold gap at *
  exact (inputs m s g p q).clear _ _ (by omega) (by omega)

private theorem east (t : Nat) (i : Int) (l : ↑(gap m s)+↑t<i) :
    run (panel m s g p q) t i=run (world m s) t i := by
  apply light_cone
  intro j a _
  have h := timing m s
  rw [panel,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem panel_tip (n : Nat) : Edge (run (panel m s g p q) (64*n)) (tip m s (64*n)) := by
  have l : ↑(gap m s)+↑(64*n:Nat)<tip m s (64*n) := by unfold tip baseSite;omega
  exact ⟨(east m s g p q _ _ l).trans (tip_at m s n).1,
    fun i a => (east m s g p q _ _ (by omega)).trans ((tip_at m s n).2 i a)⟩

private theorem panel_keeps (n : Nat) (i : Int) (l : -(↑(span m s):Int)≤i) :
    frame (install m s) (64*n) i=
      view (run (panel m s g p q) (64*n)) (tip m s (64*n)) i := by
  rw [keeps m s _ _ l,view,view,east m s g p q _ _ (by unfold tip baseSite;omega)]

/-- All eight gate inputs coexist with the same stationary site
and the exact signed reader at every command. -/
theorem panel_report (n : Nat) :
    sense (run (panel m s g p q) (64*n)) (tip m s (64*n)) (bits m s).length =
      some (Mask.atTime m s n).tag := by
  have f := fields_at m s (bits m s).length n
  rw [if_pos (Nat.le_refl _)] at f
  rw [← exact_report m s n,sense,sense,panel_gate,
    ← snapshot_local f (panel_keeps m s g p q n),← snapshot_local f (keeps m s (64*n))]

end Rule30.Double.Depth.Signed.Station
