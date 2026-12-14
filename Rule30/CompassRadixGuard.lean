import Rule30.CompassSweepEncoding

/-!
Adjacent Gray records gate a write. Blocks of w active positions
and one reserved position use widths w, w+1, w+2, … . At an active
position the next record is the sole continuation bit.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix
open Gray (index gray)

def active (w i : Nat) : Bool :=
  if i≤w then decide (i<w) else active (w+1) (i-(w+1))
termination_by i
decreasing_by omega

theorem withinBlock {w i : Nat} (h : i≤w) : active w i=decide (i<w) := by
  rw [active,if_pos h]

theorem beyond (w i : Nat) : active w (w+1+i)=active (w+1) i := by
  rw [active,if_neg (by omega),Nat.add_sub_cancel_left]

def eligible (w n i : Nat) :=
  n.testBit i=false ∧ active w i=true ∧ (gray n).testBit (i+1)=false

def terminal (w n k : Nat) := eligible w n k ∧ ∀ i<k, ¬eligible w n i

def write (n k : Nat) := n ^^^ (2^(k+1)-1)

def moves (w n v : Nat) := ∃ k, terminal w n k ∧ v=write n k

theorem only {w n k j : Nat} (h : terminal w n k) (g : terminal w n j) : k=j := by
  by_cases a : k<j
  · exact False.elim (g.2 k a h.1)
  by_cases b : j<k
  · exact False.elim (h.2 j b g.1)
  omega

theorem begins {w n k : Nat} (h : terminal w n k) : index n≤k := by
  by_cases p : k<index n
  · have u := Sweep.small p;rw [h.1.1] at u;contradiction
  omega

theorem flip (n k i : Nat) :
    (write n k).testBit i=(n.testBit i ^^ decide (i≤k)) := by
  rw [write,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  simp [Nat.lt_succ_iff]

theorem change (n k i : Nat) :
    (gray (write n k)).testBit i=((gray n).testBit i ^^ decide (i=k)) := by
  rw [Gray.bit,Gray.bit,flip,flip]
  by_cases h : i<k
  · rw [decide_eq_true (by omega),decide_eq_true (by omega),decide_eq_false (by omega)]
    simp
  by_cases p : i=k
  · rw [decide_eq_true (by omega),decide_eq_false (by omega),decide_eq_true p]
    simp
  rw [decide_eq_false (by omega),decide_eq_false (by omega),decide_eq_false p]
  simp

theorem sufficient {w n k v : Nat} (h : terminal w n k)
    (f : ∀ i, (gray v).testBit i=((gray n).testBit i ^^ decide (i=k))) :
    moves w n v := by
  refine ⟨k,h,Gray.unique (Nat.eq_of_testBit_eq fun i => ?_)⟩
  rw [f,change]

theorem opposite {w n v : Nat} (h : moves w n v) : v.testBit 0=(!n.testBit 0) := by
  obtain ⟨k,_,rfl⟩ := h
  rw [flip,decide_eq_true (Nat.zero_le _),Bool.xor_true]

theorem finish {n j : Nat} (h : j=index n) : write n j=n+1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  obtain ⟨m,u⟩ := Gray.boundary n
  rw [←h] at u
  rw [flip]
  by_cases a : i≤j
  · obtain ⟨v,w⟩ := (Gray.bits u i).1 a
    rw [v,w,decide_eq_true a]
    by_cases b : i=j
    · simp [b]
    simp [b,show i<j by omega]
  rw [decide_eq_false a,Bool.xor_false,(Gray.bits u i).2 (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Radix
