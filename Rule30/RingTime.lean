import Rule30.RingPhysical
import Rule30.RingSignal

/-!
One fixed sample schedule per initial width. Overlapping right-moving
addresses see the previous outputs as the next inputs. At a doubling,
two complete copies and a phase-selection site lie in the actual row.
-/
namespace Rule30.RingScan

def capacity (d n : Nat) := ((d+3)*3^n)*(n+1)
def time (d n : Nat) := date (capacity d n) n

theorem saved (x : Tape) (t : Nat) (i : Int) :
    row (atTime x t) i=run (row x) t (i+↑t) := by
  by_cases h : i>0
  · rw [blank _ _ h]
    have a := Cascade.ahead (row x) 0 (blank x) t (-i) (by omega)
    rw [Cascade.frame,show 0+↑t- -i=i+↑t by omega] at a
    exact a.symm
  rw [row,if_neg h,atTime,Cascade.frame,show 0+↑t-↑(-i).toNat=i+↑t by omega]

theorem enough (d n : Nat) : d+3+n≤capacity d n := by
  have e : d+3≤(d+3)*3^n := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have v : n≤(d+3)*3^n*n := Nat.le_mul_of_pos_left _ (by omega)
  rw [capacity,Nat.mul_succ]
  omega

theorem rising (d n : Nat) : capacity d n<capacity d (n+1) := by
  have p := enough d n
  have e : capacity d (n+1)=(capacity d n+(d+3)*3^n)*3 := by
    rw [capacity,capacity,Nat.pow_succ,← Nat.mul_assoc, Nat.mul_right_comm _ 3]
    rw [Nat.mul_succ ((d+3)*3^n) (n+1)]
  omega

theorem ordered (d n : Nat) : time d n<time d (n+1) :=
  (wait dark (capacity d n) _ n 0 (by have := enough d n;omega)
    (rising _ _) (by have := enough d n;omega)).1

theorem readout (x : Tape) (d n i : Nat) (hi : i<capacity d n) :
    atTime x (time d n) i=passes x n i :=
  observe _ _ _ _ (by have := enough d n;omega) hi

theorem transition (y : Tape) (d n i : Nat) (hi : i<capacity d n) :
    atTime y (time d (n+1)-time d n) i=scan y i :=
  (wait y (capacity d n) _ n i (by have := enough d n;omega) (rising _ _) hi).2

theorem following (x : Tape) (t u : Nat) :
    atTime (atTime x t) u=atTime x (t+u) := by
  rw [run_eq,run_eq,run_eq,steps_add]

theorem same_prefix {x y : Tape} {n : Nat} (e : ∀ i<n,x i=y i) (i : Nat) (hi : i<n) :
    scan x i=scan y i :=
  congrArg Carry.bit (before (i:=i+1) (fun k hk => e k (by omega)))

structure Setup where
  input : Tape
  start : Nat
  src : Source
  init : passes input start=src.body

namespace Setup
variable (g : Setup)

def pass (n : Nat) := g.start+(2+n)
def width (n : Nat) := capacity g.src.cut (g.pass n)
def tick (n : Nat) := time g.src.cut (g.pass n)
def view (n : Nat) := atTime g.input (g.tick n)

theorem sampled (n i : Nat) (hi : i<g.width n) :
    g.view n i=g.src.tape n i := by
  rw [view,tick,readout _ _ _ _ hi,pass,passes_add,g.init]
  rfl

theorem room (n : Nat) : (g.src.edge n)*(n+3)*9≤g.width n := by
  have a : capacity g.src.cut (n+2)=g.src.edge n*(n+3)*9 := by
    rw [capacity,Source.edge,Nat.pow_add,← Nat.mul_assoc,Nat.mul_right_comm _ (3^2)]
  rw [← a,width]
  have h : n+2≤g.pass n := by unfold pass;omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk]
  clear hk
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (Nat.le_of_lt (rising _ _))

theorem order (n : Nat) : g.tick n<g.tick (n+1) := ordered _ _

theorem larger (n : Nat) : g.width n<g.width (n+1) := rising _ _

theorem actual (n i : Nat) (hi : i<g.width n) :
    g.view (n+1) i=scan (g.view n) i := by
  have a := transition (g.view n) g.src.cut (g.pass n) i hi
  change atTime (atTime g.input (g.tick n)) (g.tick (n+1)-g.tick n) i=_ at a
  rw [following,Nat.add_sub_of_le (Nat.le_of_lt (g.order n))] at a
  exact a

theorem test (n i k : Nat) (hk : k<g.width n) (v : Bool) :
    atTime (replace (g.view n) i v) (g.tick (n+1)-g.tick n) k=
      scan (replace (g.src.tape n) i v) k := by
  have h := transition (replace (g.view n) i v) g.src.cut (g.pass n) k hk
  refine h.trans ?_
  apply same_prefix _ k hk
  intro l hl
  rw [replace,replace,g.sampled n l hl]

end Setup
end Rule30.RingScan
