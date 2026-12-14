import Rule30.ForwardRegisterTable

/-!
A uniform nonzero return interval, found by bounded search. The
interval is strictly shorter than the visit period. Its minimum
duration can be specified in advance. Inversion appears only in
the proof that any upper replacement at its start is allowed.
-/
namespace Rule30.ForwardRegister
open RingScan
open ForwardWall (seek found Through)
open ForwardQuarter (search)

def earlier (f : Nat → Nat) (j : Nat) := seek (fun i => f i == f j) 0 j
def later (f : Nat → Nat) (r : Nat) := seek (fun j => decide (earlier f j<j)) 0 (r+1)

theorem collision (f : Nat → Nat) (r : Nat) (a : ∀ i, f i<r) :
    let j := later f r
    earlier f j<j ∧ j≤r ∧ f (earlier f j)=f j := by
  obtain ⟨u,v,c,d,e⟩ := Cascade.duplicate r f a
  have h := search (m:=0) (fun i => f i == f v) c (by simp [e])
  have k : earlier f v<v := by simpa only [earlier,Nat.zero_add] using h.2.1
  let j := later f r
  have z := search (m:=0) (fun i => decide (earlier f i<i)) (show v<r+1 by omega)
    (by simpa using k)
  have t : j≤r := Nat.le_of_lt_succ (by simpa only [Nat.zero_add] using z.2.1)
  have w : earlier f j<j := of_decide_eq_true z.2.2
  have g := found (fun i => f i == f j) 0 j (by simp)
  exact ⟨w,t,beq_iff_eq.mp g.2.2.1⟩

/-- At the origin of each visit the answers are present. They all
recur at offset gap, the load for the next operation. -/
structure Clock (b : Board) (gap : Nat) : Prop where
  valid : b.Valid
  order : 3≤gap ∧ gap<b.P
  keep : ∀ {y k}, b.Stem y k → b.Stored (steps y gap) y

namespace Board
def series (b : Board) (q t : Nat) := b.table (q*t)
def last (b : Board) (q : Nat) := later (b.series q) (2^b.bits)
def start (b : Board) (q : Nat) := q*earlier (b.series q) (b.last q)
def stop (b : Board) (q : Nat) := q*b.last q
def gap (b : Board) (q : Nat) := b.stop q-b.start q
def timed (b : Board) (q : Nat) := b.shift (b.start q)

variable {b : Board} {q a d : Nat}

theorem slots (b : Board) (q : Nat) :
    b.start q+q≤b.stop q ∧ b.stop q≤q*2^b.bits ∧
    b.table (b.start q)=b.table (b.stop q) := by
  obtain ⟨u,v,w⟩ := collision (b.series q) (2^b.bits) (fun _ => bound _ _)
  have t := Nat.mul_le_mul_left q (Nat.succ_le_of_lt u)
  rw [Nat.mul_succ] at t
  exact ⟨t,Nat.mul_le_mul_left q v,w⟩

theorem ample (e : b.bits+q≤b.i) : q*2^b.bits<b.P := by
  have r : q*2^b.bits<2^q*2^b.bits :=
    Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
  rw [←Nat.pow_add] at r
  exact Nat.lt_of_lt_of_le r (Nat.pow_le_pow_right (by decide : 0<2)
    (show q+b.bits≤10+b.i by omega))

theorem Valid.clock (h : b.Valid) (c : a+3≤d) (e : d<b.P)
    (z : b.table a=b.table d) : Clock (b.shift a) (d-a) := by
  have r : (b.shift a).P=b.P := rfl
  refine ⟨h.shift _,by omega,?_⟩
  intro y k eq
  have w : b.Stem (passes y a) k := by
    apply ForwardReach.backward (t:=a)
    rw [cancel,←b.translated]
    exact eq
  have l := h.returned z w
  have m : steps (passes y a) d=steps y (d-a) := by
    calc
      _ = steps (passes y a) (a+(d-a)) := by rw [Nat.add_sub_of_le (by omega)]
      _ = _ := by rw [steps_add,cancel]
  rw [cancel,m] at l
  exact l.symm

theorem Valid.located (h : b.Valid) (c : 3≤q) (e : b.bits+q≤b.i) :
    b.start q+b.gap q<b.P ∧ q≤b.gap q ∧ Clock (b.timed q) (b.gap q) := by
  obtain ⟨a,d,z⟩ := b.slots q
  have r := ample e
  rw [gap]
  exact ⟨by omega,by omega,h.clock (by omega) (by omega) z⟩

end Board
end Rule30.ForwardRegister
