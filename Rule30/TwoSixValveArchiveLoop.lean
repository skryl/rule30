import Rule30.TwoSixValveArchiveRoute

/-!
The ordinary four-instruction program stops after two instructions.
Insert the fixed equality route after INCX. The received X decision
then takes a DECY detour exactly when the archived Y is positive.
All stages are on one unmodified physical orbit.
-/
namespace Rule30.Two.Six.Valve.Archive.Loop
open Ray.Field (Board Calibrated)
open Track (Machine Output)
open Dual (Dispatch)

def table : Ray.Table 3 := fun q =>
  if q=0 then .incX 1 else if q=1 then .decX 3 2 else if q=2 then .decY 0 3 else .halt

def initial (y : Nat) : Ray.State 3 := ⟨0,0,y⟩
def raised (y : Nat) : Ray.State 3 := ⟨1,1,y⟩
def loaded (y : Nat) : Ray.State 3 := ⟨1,count y,y⟩
def delivered (y : Nat) : Ray.State 3 := if y=0 then ⟨3,1,y⟩ else ⟨2,0,y⟩

theorem baseline (y : Nat) :
    Two.stopped table (iterateSource (Two.step table) (initial y) 2) := rfl

theorem raise (y : Nat) : Two.step table (initial y)=raised y := rfl

theorem decide_step (y : Nat) : Two.step table (loaded y)=delivered y := by cases y <;> rfl

theorem lower (y : Nat) : Two.step table (delivered (y+1))=initial y := rfl

theorem ending (y : Nat) : Two.stopped table (delivered y) ↔ y=0 := by
  cases y with
  | zero => exact iff_of_true rfl rfl
  | succ y => exact iff_of_false (by change Instr.decY _ _≠Instr.halt;intro h;cases h) (by omega)

structure Slot where
  base : Nat
  unit : Machine 3

def Slot.row (u : Slot) (s : Board) := s.after u.base
def Slot.now (u : Slot) := u.base+u.unit.port.now
def Ready (s : Board) (u : Slot) (y : Nat) := State (u.row s) u.unit (initial y)
def Report (s : Board) (u : Slot) (b : Bool) := Output (u.row s) u.unit b

def Round (s : Board) (u v : Slot) :=
  let r := u.row s
  ∃ w k q, Dispatch r table u.unit w ∧ Route r u.unit w k q ∧
    Dispatch (arrival r w k) table q v.unit ∧ v.base=u.base+(w.port.now+k)

def Again (s : Board) (v u : Slot) :=
  Report s v false ∧ Dispatch (v.row s) table v.unit u.unit ∧ u.base=v.base

inductive Run (s : Board) (u : Slot) : Nat → Slot → Prop where
  | start : Run s u 0 u
  | next {n : Nat} {v w x : Slot} :
      Run s u n v → Round s v w → Again s w x → Run s u (n+1) x

def Hit (s : Board) (u : Slot) (n : Nat) :=
  ∃ v w, Run s u n v ∧ Round s v w ∧ Report s w true

variable {s : Board} {u v w : Slot} {x y : Nat}

theorem Slot.good (h : Calibrated s) (u : Slot) : Calibrated (u.row s) := h.after _
theorem Slot.head (h : Calibrated s) (r : Head s) (u : Slot) : Head (u.row s) := r.after h _

theorem round (h : Calibrated s) (r : Head s) (g : Ready s u y) : ∃ v, Round s u v := by
  have a := u.good h
  have b := u.head h r
  obtain ⟨w,d,t,_⟩ := State.step b g table
  rw [raise] at t
  obtain ⟨k,q,e⟩ := route a g t (State.earlier g d)
  have f := (e.effect a g t (State.earlier g d)).1
  obtain ⟨v,z,_⟩ := f.step (b.after a _) table
  exact ⟨⟨u.base+(w.port.now+k),v⟩,w,k,q,d,e,z,rfl⟩

theorem Round.result (h : Calibrated s) (r : Head s) (g : Ready s u y) (e : Round s u v) :
    State (v.row s) v.unit (delivered y) ∧
    Report s v (decide (y=0)) ∧ u.now<v.now := by
  obtain ⟨w,k,q,d,m,t,l⟩ := e
  have a := u.good h
  have b := u.head h r
  have j := (State.next b g d).1
  rw [raise] at j
  have z : State (arrival (u.row s) w k) q (loaded y) :=
    (m.effect a g j (State.earlier g d)).1
  have c := z.next (b.after a _) t
  rw [decide_step,ending] at c
  have p : v.row s=arrival (u.row s) w k := by rw [Slot.row,l,arrival,Slot.row,Log.after_add]
  unfold Report
  rw [p]
  refine ⟨c.1,?_,?_⟩
  · obtain ⟨_,f,_,x⟩ := z.choose_spec.1.step (b.after a _) table
    rw [f.unique t] at x
    by_cases y0 : y=0
    · rw [decide_eq_true y0];exact c.2.mpr y0
    rw [decide_eq_false y0]
    cases k0 : Grid.bit table (Finite.step table z.choose).1 with
    | false => rw [k0] at x;exact x
    | true => rw [k0] at x;exact False.elim (y0 (c.2.mp x))
  have := State.later g d
  unfold Slot.now
  omega

end Rule30.Two.Six.Valve.Archive.Loop
