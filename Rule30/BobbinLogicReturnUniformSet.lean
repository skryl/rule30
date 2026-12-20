import Rule30.BobbinLogicBranchFeedback
import Rule30.BobbinLogicReturnUniformDigit

/-!
Control of the last sweep. A zero-sum increment in each five-way
family is enough to realize any Boolean result, since each bit can
be encoded by two adjacent residues. These labels can be installed
simultaneously without touching any earlier phase.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
open Action (act shift below)
open Branch (Match jump weight sec sum Same)
set_option Elab.async false

def encode (b : Bool) : Digit := if b then 0 else 2

def decode (d : Digit) := decide (d.val < 2)

def inc (z j : Digit) : Digit := if j.val < z.val then 1 else 0

theorem sum_inc (z : Digit) : sum (inc z) = z := by decide +revert

theorem balance (v : Digit → Digit) :
    sum (fun j => v j + inc (0-sum v) j) = 0 := by
  have a (f g : Digit → Digit) : sum (fun j => f j + g j) = sum f + sum g := by
    have d (a b c d : Digit) : a+b+(c+d) = a+c+(b+d) := by decide +revert
    rw [sum,sum,sum,d (f 0) (g 0),d (f 0+f 1) (g 0+g 1),
      d (f 0+f 1+f 2) (g 0+g 1+g 2), d (f 0+f 1+f 2+f 3) (g 0+g 1+g 2+g 3)]
  rw [a v (inc _),sum_inc]
  exact (show ∀ x : Digit,x+(0-x)=0 by decide) _

def basic (y : Tape → Digit) (bit : Tape → Bool) (p : Tape) (j : Digit) :=
  encode (bit (p++[j])) - y (p++[j])

def label (y : Tape → Digit) (bit : Tape → Bool) (p : Tape) (j : Digit) :=
  basic y bit p j + inc (0-sum (basic y bit p)) j

theorem correct (y : Tape → Digit) (bit : Tape → Bool) (p : Tape) (j : Digit) :
    decode (y (p++[j]) + label y bit p j) = bit (p++[j]) :=
  (show ∀ (a : Digit) (b : Bool) (u v : Digit),
    decode (a + (encode b - a + inc u v)) = b by decide) _ _ _ _

theorem blank (p : Tape) : below [] p = [] := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

variable {n : Nat} {w : Tape}

/-- The zero sibling sum at the next depth follows from the mass law
at the preceding depth. -/
theorem mass_zero (h : Same (n+2) w []) (p : Tape) (l : p.length=n+1) :
    weight (below w p) = 0 := by
  obtain ⟨s,i,rfl,r⟩ := Action.split l
  have q : Same (0+2) (below w s) [] := by
    intro t size
    have a := h (s++t) (by rw [List.length_append,r,size])
    rw [Action.extend,Action.extend,h.smaller (by omega) s r,blank] at a
    exact List.append_cancel_left a
  have z (j : Digit) : jump (sec (below w s) j)=0 := (q.atChild j).jumpEq
  have u : weight (below w s)=0 := q.matchEq.2
  rw [Action.below.append]
  change weight (sec (below w s) i) = _
  rw [Branch.law,u,z,z]
  rfl

def Adjust (n : Nat) (y : Tape → Digit) (bit : Tape → Bool) (w : Tape) :=
  Same (n+2) w [] ∧
  ∀ s : Tape, s.length=n+2 → decode (y s + shift w s) = bit s

theorem installSafe (n : Nat) (y : Tape → Digit) (bit : Tape → Bool) :
    ∃ w, Same (n+2) w [] ∧ ∀ s : Tape, s.length=n+2 →
      decode (y s + shift w s) = bit s ∧ y s + shift w s ≠ 4 := by
  let g p j := if p.length = n+1 then label y bit p j else 0
  obtain ⟨w,a,b,d⟩ := Branch.table (n+2) 0 0 g
  have h : Same (n+2) w [] := by
    apply Branch.determine (n+1) (show Match w [] from ⟨a,b⟩)
    intro p l i ne
    rw [d p (by omega) i ne,Branch.labels,blank,show g p i=0 from if_neg (by omega)]
    rfl
  refine ⟨w,h,?_⟩
  intro s size
  obtain ⟨p,j,rfl,l⟩ := Action.split size
  have u : Branch.shifts (sec (below w p)) = label y bit p := by
    refine Branch.forceLast ?_ ?_
    · rw [Branch.total,mass_zero h p l]
      exact (balance _).symm
    · intro i ne
      have r := d p (by omega) i ne
      rw [Action.below.append,show g p i = label y bit p i from if_pos l] at r
      exact r
  rw [shift,Affine.endAt,Action.below.append]
  change decode (y (p++[j]) + (0 + Branch.shifts (sec (below w p)) j)) = _ ∧
      y (p++[j]) + (0 + Branch.shifts (sec (below w p)) j) ≠ 4
  rw [u,show ∀ a : Digit,0+a=a by decide]
  exact ⟨correct .., (show ∀ (a : Digit) (b : Bool) (u v : Digit),
    a + (encode b - a + inc u v) ≠ 4 by decide) _ _ _ _⟩

theorem install (n : Nat) (y : Tape → Digit) (bit : Tape → Bool) :
    ∃ w, Adjust n y bit w := by
  obtain ⟨w,a,b⟩ := installSafe n y bit
  exact ⟨w,a,fun s l => (b s l).1⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
