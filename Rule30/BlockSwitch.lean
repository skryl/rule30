import Rule30.BlockPulse

/-!
A finite certificate of switches for an unbounded strip. A certificate
row describes two legal boundary actions, with an optional second one.
After a short prefix the blank exterior alone supplies all switches.
-/
namespace Rule30.BlockCut
open Arithmetic

def changes (x y i : Nat) := decide ((x ^^^ y) % 2^(i+1) = 2^i)

theorem from_change {x y i : Nat} (c : changes x y i = true) :
    Agree i (bits y) (bits x) ∧ bits y i ≠ bits x i := by
  have e := (of_decide_eq_true c : (x ^^^ y) % 2^(i+1) = 2^i)
  have h (j : Nat) (lt : j≤i) := congrArg (fun z => Nat.testBit z j) e
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_two_pow] at h
  constructor
  · intro j lt
    exact (show x.testBit j = y.testBit j by
      simpa [show j<i+1 by omega, Nat.ne_of_lt lt,Nat.ne_of_gt lt] using h j (by omega)).symm
  · have a := h i (by omega)
    intro q
    change y.testBit i = x.testBit i at q
    simp [q] at a

theorem shift_blank (x k p : Nat) : pulse 0 (x <<< k) p = pulse 0 x p <<< k := by
  induction p generalizing x with
  | zero => rfl
  | succ p ih =>
    have step : gates (x <<< k) 0 = gates x 0 <<< k := by
      simp [gates,Nat.shiftLeft_xor_distrib,Nat.shiftLeft_or_distrib,
        ← Nat.shiftLeft_add,Nat.add_comm k]
    rw [pulse,pulse,step,show eastStep 0=0 by rfl,ih]

variable {L : Row → Prop} {a : Int} {n p q k j z c : Nat} {y : Row}

theorem higher (h : Splice L a) (l : L empty) (cl : Closed L p)
    (b : changes 1 (pulse 0 1 p) q=true) (lt : q≤j) : Switch (Seen L a) j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lt
  refine ⟨wire 0 p,bits (1 <<< k),blank_wire l cl h,?_⟩
  rw [← pulse_sound,shift_blank]
  obtain ⟨eq,dif⟩ := from_change b
  constructor
  · intro i hi
    rw [bits,bits,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
    by_cases e : i≥k
    · rw [decide_eq_true e,Bool.true_and,Bool.true_and];exact eq _ (by omega)
    simp [e]
  · rw [bits,bits,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,decide_eq_true (by omega),
      Bool.true_and,Bool.true_and,Nat.add_sub_cancel]
    exact dif

/-- Contact 0 uses the empty exterior. Contact k+1 uses the actual
eastern data after k macro steps. -/
def contactAt (p z : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => advance z (p*k)

def valid (p n : Nat) (k : Nat) := decide (2*p*k≤n)

theorem permitted (h : Splice L a) (l : L empty) (cl : Closed L p)
    (ok : L y) (w : patch y a z n) (v : valid p n k=true) :
    Permits (Seen L a) (wire (contactAt p z k) p) := by
  cases k with
  | zero => exact blank_wire l cl h
  | succ k =>
    have c : 2*p*(k+1)≤n := of_decide_eq_true v
    exact channel ok cl h w k (by rw [Nat.mul_succ,Nat.mul_assoc] at c;omega)

/-- An 8-bit starting value followed by two 8-bit selectors. Zero
in the second selector skips the second operation. -/
def test (p n z i c : Nat) : Bool :=
  let x := c%256
  let b := c/256%256
  let d := c/65536
  let r := pulse (contactAt p z b) x p
  valid p n b && valid p n d &&
    changes x (if d=0 then r else pulse (contactAt p z d) r p) i

theorem test_ok (h : Splice L a) (l : L empty) (cl : Closed L p)
    (ok : L y) (w : patch y a z n) (v : test p n z j c=true) :
    Switch (Seen L a) j := by
  simp only [test,Bool.and_eq_true] at v
  have b := permitted h l cl ok w v.1.1
  have d := permitted h l cl ok w v.1.2
  by_cases e : c/65536=0
  · rw [if_pos e] at v
    refine ⟨_,bits (c%256),b,?_⟩
    rw [← pulse_sound]
    exact from_change v.2
  · rw [if_neg e] at v
    refine ⟨_,bits (c%256),b.join d,?_⟩
    rw [scan_append,←pulse_sound,←pulse_sound]
    exact from_change v.2

structure Survey where
  clock : Nat
  depth : Nat
  base : Nat → Nat

/-- One packed row for each edge phase, first arrival offset and low bit. -/
def entry (q t b i : Nat) := (t >>> (24*(q*b+i))) % 16777216

def Survey.check (u : Survey) (s : Palette) :=
  changes 1 (pulse 0 1 u.clock) u.depth &&
  s.words.all (fun z => (List.range (2*u.clock)).all fun b =>
    (List.range u.depth).all fun i =>
      test u.clock s.width (z <<< b) i (entry u.depth (u.base z) b i))

theorem Survey.switches {s : Palette} {r : Survey} (hc : r.check s=true)
    (h : Splice L a) (l : L empty) (cl : Closed L r.clock)
    (ok : L y) {b : Nat} (b0 : b<2*r.clock) (inS : z∈s.words)
    (w : patch y a (z <<< b) s.width) (j : Nat) :
    Switch (Seen L a) j := by
  simp only [Survey.check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hc
  by_cases e : j<r.depth
  · exact test_ok h l cl ok w (hc.2 z inS b b0 j e)
  · exact higher h l cl hc.1 (by omega)

end Rule30.BlockCut
