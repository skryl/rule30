import Rule30.QuickLibrarySteerSignal

/-!
A physical return is equivalent to a logical trigger. The time test at
site zero cannot complete before the first successful steering decision.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Signal
open Watched (pack)

variable {x : Row} {j : Int} {w t n : Nat}

/-- Eleven ticks translate the intact plate by 275 sites, or one site
modulo 137. A high cell that falls must have had a high left neighbor. -/
theorem plateQuiet (j : Int) (t : Nat) : ¬ matchAt (wall j) t := by
  have shift : run (wall j) (t+11) 0 = run (wall j) t (-1) := by
    rw [run_wall,run_wall]
    unfold wall base
    rw [show (0-(j+25*↑(t+11:Nat)))%137=(-1-(j+25*↑t))%137 by omega]
  rintro ⟨p,q,r⟩
  rw [shift] at r
  rw [run,step,show (0:Int)-1= -1 by rfl,r,p] at q
  simp [localRule] at q

theorem witness (h : Ready x j w) (far : 19≤j) (e : matchAt x t) :
    ∃ r≤t+11, reports (run x r) := by
  apply Classical.byContradiction
  intro silent
  have same (r : Nat) (hr : r≤t+11) : run x r 0 = run (wall j) r 0 :=
    untouched (j:=j) (fun i _ => h.head.rail _ (by omega))
      (fun u le event => silent ⟨u,by omega,event⟩) 0 (by decide)
  apply plateQuiet j t
  unfold matchAt at e
  rwa [same t (by omega),same (t+1) (by omega),same (t+11) (by omega)] at e

theorem afterDecision (h : Ready x j w) (far : 19≤j) (l : live w n)
    (e : matchAt x t) : 11*n+11 ≤ t+11 := by
  obtain ⟨s,u⟩ := h.passes far l
  obtain ⟨r,le,o⟩ := witness h far e
  have ge : 11*n≤r := Nat.le_of_not_gt (fun early => u _ early o)
  have q : 11≤r-11*n := by
    apply Nat.le_of_not_gt
    intro early
    apply s.quiet (by omega) early
    rwa [←run_add,Nat.add_sub_of_le ge]
  omega

theorem returnMatch (h : Ready x j w) (far : 19≤j) (on : done w) :
    heard x := by
  rcases h.turn on with early|late
  · obtain ⟨u,_,e⟩ := arrives early (by omega)
    exact ⟨142+u,(delay _ _).mpr e⟩
  obtain ⟨u,_,e⟩ := arrives late (by omega)
  exact ⟨153+u,(delay _ _).mpr e⟩

theorem exactSignal (h : Ready x j w) (far : 19≤j) :
    heard x ↔ Halts advance done w := by
  constructor
  · rintro ⟨t,hit⟩
    obtain ⟨r,_,e⟩ := witness h far hit
    exact (Motor.correct h far).mpr ⟨r,e⟩
  rintro ⟨k,hk⟩
  induction k generalizing x j w with
  | zero => exact returnMatch h far hk
  | succ k ih =>
    cases e : trigger w with
    | true => exact returnMatch h far e
    | false =>
      obtain ⟨u,event⟩ := ih (h.next e) (by omega) hk
      exact ⟨11+u,(delay _ _).mpr event⟩

theorem literalSignal (u : List Bool) :
    heard (code.row u) ↔ Halts advance done (pack u) :=
  exactSignal (encoded u) (by decide)

end Rule30.Quick.Seven.Library.Steer.Motor.Signal
