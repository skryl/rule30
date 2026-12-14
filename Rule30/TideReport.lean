import Rule30.TideReader

/-!
A single-site time code for the remote bit. The first one at the
physical NOR output arrives after T+1 ticks for zero and T+2 ticks
for one. The two inputs have the same earlier boundary trajectory.
This deliberately scheduled read is distinct from the open-ended
crossing alarm.
-/
namespace Rule30.Tide.Reader

variable (r : Reader) (b : Bool) (w : List Bool)

theorem silent (u : Nat) (h : u≤r.time) :
    run (r.seed b w).x u (r.site+1)=false := by
  rw [r.common _ _ _ _ (by unfold address;omega)]
  apply r.base.zeroes
  change r.site-↑r.time+↑u<r.site+1
  omega

theorem arrive : run (r.seed b w).x (r.time+1) (r.site+1)=(!b) :=
  (r.gate b w).2.2.2.2.1

theorem follow :
    run (r.seed true w).x (r.time+2) (r.site+1)=true := by
  let s := r.seed true w
  have u := r.gate true w
  have lo : run s.x (r.time+1) r.site=false := by
    have a : run s.x r.time (r.site-1)=true := by
      rw [(s.cut r.time).before _ (by change r.site-1<(r.seed true w).pos r.time;rw [u.1];omega)]
      exact (selected r.enabled).1
    have c : run s.x r.time r.site=true := by
      have z := (s.cut r.time).first
      change run s.x r.time ((r.seed true w).pos r.time)=
        !substrate r.time ((r.seed true w).pos r.time) at z
      rw [u.1,(selected r.enabled).2.1] at z
      exact z
    rw [run,step,a,c]
    rfl
  have hi : run (r.seed true w).x (r.time+1) (r.site+2)=true := by
    rw [run,step,show r.site+2-1=r.site+1 by omega,
      r.silent _ _ _ (Nat.le_refl _),r.input]
    rfl
  change step (run (r.seed true w).x (r.time+1)) (r.site+1)=true
  rw [step,show r.site+1-1=r.site by omega,show r.site+1+1=r.site+2 by omega,r.arrive,hi]
  change run (r.seed true w).x (r.time+1) r.site=false at lo
  rw [lo]
  rfl

def pulse : Detector where
  start := 0
  pattern := [true]
  nonempty := by decide

theorem pulse_iff (x : Row) : pulse.fires x ↔ x 0=true := by
  constructor
  · intro h
    simpa [pulse] using h ⟨0,by decide⟩
  intro h j
  have : j.val=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
  have e : j=(⟨0,by decide⟩ : Fin pulse.pattern.length) := Fin.ext this
  rw [e]
  simpa [pulse] using h

theorem report (n : Nat) :
    let t := 42*n+25+b.toNat
    let x := ((make n 0).seed b w).x
    pulse.fires (run x t) ∧ ∀ u<t, ¬pulse.fires (run x u) := by
  have a := (make n 0).arrive b w
  have f := (make n 0).follow w
  have s := (make n 0).silent b w
  simp only [show (make n 0).site+1=0 by rfl,
    show (make n 0).time=42*n+24 from rfl] at a f s
  simp only [pulse_iff]
  constructor
  · cases b
    · exact a
    exact f
  intro u h
  by_cases l : u≤42*n+24
  · rw [s u l]
    decide
  cases b <;> simp at h
  · omega
  rw [show u=42*n+24+1 by omega,a]
  decide

end Rule30.Tide.Reader
