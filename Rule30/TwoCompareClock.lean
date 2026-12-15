import Rule30.DoubleCounter
import Rule30.TwoMachine

/-!
The two integer dates are spaced in units of 2048 Rule 30 ticks.
At fixed offsets from a comparison, site zero itself tests the two
operands in sequence. This holds even when both are positive and the
first report is arbitrarily far away.
-/
namespace Rule30.Two.Compare
open Double
open Double.Mask (Table atTime last first span tags)

def phase (m : Table) (i j z : Int) :=
  let s := State.pulse i j
  world ((stored m).terminal m s) (z-64*last m s)

variable (m : Table) (i j z : Int)

theorem phase_after (t : Nat) :
    run (phase m i j z) t=phase m i j (z+t) := by
  simp only [phase,world.after]
  rw [show z-64*last m (State.pulse i j)+↑t=z+↑t-64*last m (State.pulse i j) by omega]

theorem phase_zero : phase m i j 0=install m (State.pulse i j) := by
  simp [phase,install,Compiler.install,Int.mul_neg]

theorem phase_warm : phase m i j (-64)=Stored.warm m (State.pulse i j) := by
  have h := Stored.warm_at m (State.pulse i j) 0
  simpa only [phase,run,Int.natCast_zero,Int.zero_sub] using h.symm

theorem shift : phase m i j (z+2048)=phase m (i-1) (j-1) z := by
  let s := State.pulse i j
  have h : State.pulse (i-1) (j-1)=atTime m s 32 := by
    rw [show (32:Int)=32*1 by rfl,Mask.atTime_block]
    simp only [s,State.pulse]
    congr 1 <;> omega
  simp only [phase,h,Compiler.terminal_atTime,Mask.last_atTime]
  unfold s
  rw [show z+2048-64*last m (State.pulse i j)=z-64*(last m (State.pulse i j)-32) by omega]

theorem fires : both.fires (phase m i j z) ↔ z=2048*i ∧ i=j := by
  rw [both.signal,phase]
  rw [((stored m).track m (State.pulse i j) z).1,Mask.value]
  split
  · rw [Mask.pulse_joint]; omega
  omega

private theorem slot_read (i j : Nat) (k : Nat) (hk : k=7 ∨ k=6) :
    phase m i j (-↑k) 0=
      Pulse.slot ⟨(State.pulse i j).tag,State.tag_lt_four _⟩ k := by
  let s := State.pulse i j
  by_cases a : s.tag≠0
  · have b := Mask.bounds (m:=m) (s:=s) (t:=0) (by rwa [Mask.atTime_zero])
    have v := Mask.span_eq m s
    let u := (last m s).toNat
    have le : u≤span m s := by unfold u;omega
    have g : tags m s u=⟨s.tag,State.tag_lt_four _⟩ := by
      apply Fin.ext
      simp only [tags,show last m s-↑u=0 by unfold u;omega,Mask.atTime_zero]
    change world ((stored m).terminal m s) (-↑k-64*last m s) 0=_
    rw [show -(k:Int)-64*last m s= -↑(64*u+k:Nat) by unfold u;omega,
      Stored.sample m s (by unfold Stored.distance;omega),
      Pulse.sample_at _ le (by omega),g]
  have h : i≠0 ∧ j≠0 := by
    rw [ne_eq,Classical.not_not,State.tag_eq_zero] at a
    simp only [s,State.pulse] at a
    omega
  have f : 16≤first m s := by
    have c := (Mask.c_interval m s).2 (32*j)
    have low : Mask.firstB m s=32*i := by
      apply (Mask.pulse_b ..).mp
      exact ((Mask.b_interval m s).2 _).mpr ⟨Int.le_refl _,(Mask.b_interval m s).1⟩
    have zc := c.mp ((Mask.pulse_c m i j j).mpr rfl)
    have := (Mask.dwell m s).2
    unfold first
    omega
  have r : (stored m).edge m (Mask.prev m s)+↑(64-k:Nat)<0 := by
    have e : Mask.prev m s=atTime m s (-1) := by
      rw [show (-1:Int)=0-1 by rfl,Mask.atTime_pred,Mask.atTime_zero]
    rw [e,Compiler.edge,Compiler.position_atTime,Compiler.position,Compiler.origin,
        show (stored m).panel.extra+(stored m).panel.low=0 by rfl,show (stored m).padding=2 by rfl]
    omega
  have right := (stored m).rightmost m (Mask.prev m s)
  have quiet (x : Row) (p : Int) (e : ∀ q>p, x q=false) (n : Nat) :
      ∀ q>p+n, run x n q=false := by
    induction n with
    | zero => simpa [run] using e
    | succ n ih =>
      intro q hq
      rw [run,Rule30.step,localRule,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
      rfl
  rw [show -(k:Int)= -64+↑(64-k:Nat) by omega,← phase_after,phase_warm]
  have q : run (Stored.warm m (State.pulse i j)) (64-k) 0=false :=
    quiet _ _ right.2 (64-k) 0 (by omega)
  rw [q]
  have zero : (⟨s.tag,State.tag_lt_four _⟩ : Fin 4)=0 :=
    Fin.ext (Classical.not_not.mp a)
  change false=Pulse.slot ⟨s.tag,State.tag_lt_four _⟩ k
  rw [zero]
  rcases hk with rfl|rfl <;> decide

/-- Two consecutive single-cell reads. The second tests the
untouched Y register on either exit from the X instruction. -/
theorem tests (i j : Nat) :
    phase m i j (-7) 0=decide (i=0) ∧ phase m i j (-6) 0=decide (j=0) := by
  rw [show (-7:Int) = -↑(7:Nat) by rfl,show (-6:Int) = -↑(6:Nat) by rfl,
    slot_read _ _ _ _ (Or.inl rfl),slot_read _ _ _ _ (Or.inr rfl)]
  have e : ∀ a : Fin 4,
      Pulse.slot a 7=decide (a.val%2=1) ∧ Pulse.slot a 6=decide (2≤a.val) := by decide
  have u := e ⟨(State.pulse i j).tag,State.tag_lt_four _⟩
  simp only [State.tag_b,State.tag_c] at u
  simpa [State.pulse,show 30*(i:Int)=0 ↔ i=0 by omega,
    show 16*(j:Int)=0 ↔ j=0 by omega] using u

end Rule30.Two.Compare
