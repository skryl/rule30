import Rule30.DoubleMachine
import Rule30.DoubleScheduleOrder
import Rule30.DoubleScheduleTimed

/-!
Compare two natural numbers by the first stationary report. Each
number selects the date of a single flag. The first report gives
the order and one tick later site 9 gives equality, active low.
-/
namespace Rule30.Double
open Rotor.Front.Pair.Compass.Four.Signed (alarm)

namespace Compiler
variable (c : Compiler)

/-- A set table bit at phase zero excludes two joint reports on a run. -/
theorem joint_unique_tick {m : Mask.Table} (bit : m 0=true) {s : State} {t u : Nat}
    (h : both.fires (run (c.install m s) t)) (g : both.fires (run (c.install m s) u)) :
    t=u := by
  obtain ⟨i,rfl,a⟩ := (c.joint m s t).mp h
  obtain ⟨j,rfl,b⟩ := (c.joint m s u).mp g
  have := Mask.joint_unique bit ((State.tag_three _).mpr a) ((State.tag_three _).mpr b)
  omega

theorem joint_unique_iff (m : Mask.Table) :
    (∀ (s : State) (t u : Nat), both.fires (run (c.install m s) t) →
      both.fires (run (c.install m s) u) → t=u) ↔ m 0=true := by
  constructor
  · intro h
    cases e : m 0 with
    | false =>
      have a := Mask.joint_repeat e
      have t := (c.joint m ⟨0,0,0⟩ 0).mpr ⟨0,rfl,(State.tag_three _).mp a.1⟩
      have u := (c.joint m ⟨0,0,0⟩ 64).mpr ⟨1,rfl,(State.tag_three _).mp a.2⟩
      exact False.elim ((by decide : (0:Nat)≠64) (h _ _ _ t u))
    | true => rfl
  · exact fun bit _ _ _ => c.joint_unique_tick bit

/-- Use independent linear encodings of i and j with any table. The
joint detector is armed on every tick, including between commands. -/
theorem pulse_joint (m : Mask.Table) (i j t : Nat) :
    both.fires (run (c.install m (State.pulse i j)) t) ↔ t=2048*i ∧ i=j := by
  rw [joint]
  constructor
  · rintro ⟨n,e,h⟩
    rw [← State.tag_three,Mask.pulse_joint] at h
    omega
  · rintro ⟨e,h⟩
    refine ⟨32*i,by omega,?_⟩
    rw [← State.tag_three,Mask.pulse_joint]
    omega

theorem pulse_equality (m : Mask.Table) (i j : Nat) :
    both.eventually (c.install m (State.pulse i j)) ↔ i=j := by
  constructor
  · rintro ⟨t,h⟩
    exact ((c.pulse_joint m i j t).mp h).2
  · intro h
    exact ⟨2048*i,(c.pulse_joint m i j _).mpr ⟨rfl,h⟩⟩

/-- B enables the gate on its own date, regardless of the second
operand. A single physical cell then distinguishes equality. -/
theorem pulse_gate (m : Mask.Table) (i j : Nat) :
    let x := c.install m (State.pulse i j)
    alarm.fires (run x (2048*i)) ∧ (run x (2048*i+1) 9=false ↔ i=j) := by
  have h : alarm.fires (run (c.install m (State.pulse i j)) (2048*i)) := by
    rw [event]
    exact ⟨32*i,by omega,Or.inl ((Mask.pulse_b ..).mpr (by omega))⟩
  refine ⟨h,?_⟩
  rw [run,(gate h).2,pulse_joint]
  simp

/-- The C flag may occupy a short interval around its own date. -/
theorem pulse_window (m : Mask.Table) (i j t : Nat)
    (h : alarm.fires (run (c.install m (State.pulse i j)) t)) :
    t=2048*i ∨ (t ≤ 2048*j+1024 ∧ 2048*j ≤ t+1024) := by
  obtain ⟨n,rfl,b|z⟩ := (c.event _ _ _).mp h
  · rw [Mask.pulse_b] at b
    omega
  have u := (Mask.pulse_c m i j j).mpr rfl
  rw [(Mask.c_interval _ _).2] at z u
  have := (Mask.dwell m (State.pulse i j)).2
  omega

private theorem pulse_origin (m : Mask.Table) (i : Nat) :
    Mask.first m (State.pulse i 0)=Mask.firstC m (State.pulse 0 0) := by
  let s := State.pulse i 0
  let r := State.pulse 0 0
  have same (t : Int) : (Mask.atTime m s t).c=(Mask.atTime m r t).c := by
    have e : s=r.delay i 0 := by simp [s,r,State.pulse,State.delay]
    rw [e,Mask.delay_c]
    simp
  have a := Mask.c_interval m r
  have b := (Mask.pulse_c m 0 0 0).mpr rfl
  have z := (a.2 _).mp b
  have low : Mask.first m s ≤ Mask.firstC m r := by
    apply (Mask.bounds (m:=m) (s:=s) (t:=Mask.firstC m r) ?_).1
    rw [ne_eq,State.tag_eq_zero,same]
    exact fun e => e.2 ((a.2 _).mpr ⟨Int.le_refl _,a.1⟩)
  have h := Mask.first_active m s
  rw [ne_eq,State.tag_eq_zero,same,(show s=State.pulse i 0 from rfl),
      ne_eq,Mask.pulse_b,ne_eq,a.2] at h
  change Mask.first m (State.pulse i 0)=Mask.firstC m r
  unfold s at low
  omega

/-- Even the complete future of the controller and its right exterior
is unchanged when B is delayed here. The absolute positions agree. -/
theorem pulse_same_controller (m : Mask.Table) (i : Nat) :
    let s := State.pulse i 0
    let r := State.pulse 0 0
    c.position m s=c.position m r ∧
      ∀ t k : Nat, run (c.install m s) t (c.position m s+t+k) =
        run (c.install m r) t (c.position m r+t+k) := by
  have w : Mask.code m (State.pulse i 0)=Mask.code m (State.pulse 0 0) := by
    apply Mask.same_residues.mpr
    simp [State.pulse,State.p,State.q,show (30*(i:Int))%2=0 by omega]
  constructor
  · have z := pulse_origin m 0
    rw [Int.natCast_zero] at z
    rw [position,position,origin,origin,pulse_origin m i,z]
  intro t k
  rw [strip_after (c.controller m (State.pulse i 0)) t k,
    strip_after (c.controller m (State.pulse 0 0)) t k,w]

theorem pulse_gate_split (m : Mask.Table) (i : Nat) (hi : 0<i) :
    run (c.install m (State.pulse 0 0)) 1 9=false ∧
    run (c.install m (State.pulse i 0)) 1 9=true := by
  have h := (c.branch m (State.pulse i 0)
    (by simp [State.tag_eq_zero,State.pulse])).2.2
  have g := (c.branch m (State.pulse 0 0) (by decide)).2.2
  constructor
  · exact g.mpr (by decide)
  have p : (State.pulse i 0).b ≠ 0 := by simp only [State.pulse]; omega
  cases e : run (c.install m (State.pulse i 0)) 1 9
  · exact False.elim (p (h.mp e).1)
  · rfl

/-- The classifier can be arbitrary. It receives the absolute launch
position and every bit on or to the right of the port at every tick. -/
theorem no_controller_test (m : Mask.Table) (test : Int → (Nat → Nat → Bool) → Prop) :
    ¬∀ s : State, test (c.position m s)
      (fun t k => run (c.install m s) t (c.position m s+t+k)) ↔
      both.eventually (c.install m s) := by
  intro h
  have u := h (State.pulse 1 0)
  have v := h (State.pulse 0 0)
  obtain ⟨p,e⟩ := c.pulse_same_controller m 1
  rw [Int.natCast_one] at p e
  have q := funext fun t => funext fun k => e t k
  rw [q,p] at u
  have eq : both.eventually (c.install m (State.pulse 0 0)) :=
    (c.pulse_equality m 0 0).mpr rfl
  exact (by decide : (1:Nat)≠0) ((c.pulse_equality m 1 0).mp (u.mp (v.mpr eq)))

/-- A single phase works for all pairs of inputs. Each signed
register is a fixed multiple of just one of the inputs. -/
theorem scaled_order (m : Mask.Table) (p : Fin 16) (hp : p≠0) (bit : m p=false)
    (i j : Nat) :
    let x := c.install m (State.scaled p i j)
    let t := 2048 * min i j
    (∀ k < t, ¬alarm.fires (run x k)) ∧
    alarm.fires (run x t) ∧
    flags (run x t) = (if i<j then 1 else if j<i then 2 else 3) ∧
    (run x (t+1) 9=false ↔ i=j) := by
  let s := State.scaled p i j
  let t := 2048 * min i j
  obtain ⟨first,v⟩ := Mask.scaled_first m p hp bit i j
  have e := c.all_ticks m s t
  rw [show (↑t:Int)=64*(32*min (↑i:Int) ↑j) by unfold t;omega,Mask.value_launch] at e
  unfold s at e
  rw [v] at e
  have h := e.2.mpr (by split <;> (first | omega | split <;> omega))
  refine ⟨?_,h,?_,?_⟩
  · intro k hk a
    have := (Mask.value_bounds ((c.all_ticks _ _ _).2.mp a)).1
    omega
  · rw [(e.enabled (e.2.mp h)).2]
    simp
  · rw [run,(gate h).2,both.signal,e.1]
    split <;> (first | omega | split <;> omega)

/-- Exact characterization of tables admitting a first positive-time
report with both flags, even when the encoding may choose any state. -/
theorem first_joint_iff (m : Mask.Table) :
    (∃ (s : State) (t : Nat), 0<t ∧ both.fires (run (c.install m s) t) ∧
      ∀ k < t, ¬alarm.fires (run (c.install m s) k)) ↔
    ∃ p : Fin 16, p≠0 ∧ m p=false := by
  constructor
  · rintro ⟨s,t,pos,h,silent⟩
    obtain ⟨n,rfl,b⟩ := (c.joint _ _ _).mp h
    apply Mask.bit_of_entry (m:=m) ((State.tag_three _).mpr b)
    rw [← Mask.atTime_pred,show (↑n:Int)-1=↑(n-1:Nat) by omega]
    apply Classical.byContradiction
    intro active
    have e := (c.now m _).2.mpr active
    rw [← launch] at e
    exact silent _ (by omega) e
  · rintro ⟨p,h,b⟩
    obtain ⟨quiet,enabled,_,read⟩ := c.scaled_order m p h b 1 1
    refine ⟨State.scaled p 1 1,2048,by decide,?_,quiet⟩
    have g := read.mpr rfl
    rw [run,(gate enabled).2] at g
    exact g

/-- No qualification by command boundaries is needed. -/
theorem timed_report (i j t : Nat) :
    Report (run (c.install Mask.base (State.timed i j)) t)
      ((if t=64*i then 1 else 0) + (if t=64*j then 2 else 0)) := by
  have v : Mask.value Mask.base (State.timed i j) t =
      (if t=64*i then 1 else 0) + (if t=64*j then 2 else 0) := by
    rw [Mask.value]
    split
    · rw [← State.atTime,State.timed_tag]
      split <;> split <;> split <;> split <;> omega
    · rw [if_neg (by omega),if_neg (by omega)]
  rw [← v]
  exact c.all_ticks _ _ _

theorem timed_events (i j t : Nat) :
    alarm.fires (run (c.install Mask.base (State.timed i j)) t) ↔ t=64*i ∨ t=64*j := by
  rw [(c.timed_report i j t).2]
  split <;> split <;> omega

theorem timed_joint (i j t : Nat) :
    both.fires (run (c.install Mask.base (State.timed i j)) t) ↔ t=64*i ∧ i=j := by
  rw [both.signal,(c.timed_report i j t).1]
  split <;> split <;> omega

theorem timed_equality (i j : Nat) :
    both.eventually (c.install Mask.base (State.timed i j)) ↔ i=j := by
  constructor
  · rintro ⟨t,h⟩
    exact ((c.timed_joint i j t).mp h).2
  · intro h
    exact ⟨64*i,(c.timed_joint i j _).mpr ⟨rfl,h⟩⟩

/-- Read 1 for i less than j, 2 for j less than i, and 3 for
equality. The fixed gate on the very next tick tests this last case. -/
theorem timed_order (i j : Nat) :
    let x := c.install Mask.base (State.timed i j)
    let t := 64 * min i j
    (∀ k < t, ¬alarm.fires (run x k)) ∧
    alarm.fires (run x t) ∧
    flags (run x t) = (if i<j then 1 else if j<i then 2 else 3) ∧
    (run x (t+1) 9=false ↔ i=j) := by
  let t := 64 * min i j
  have h : alarm.fires (run (c.install Mask.base (State.timed i j)) t) :=
    (c.timed_events i j t).mpr (by unfold t; omega)
  refine ⟨?_,h,?_,?_⟩
  · intro k hk
    rw [timed_events]
    omega
  · have e := c.timed_report i j t
    rw [(e.enabled (e.2.mp h)).2]
    unfold t
    split <;> split <;> split <;> (first | omega | split <;> omega)
  · rw [run,(gate h).2,timed_joint]
    unfold t
    omega

end Compiler
end Rule30.Double
