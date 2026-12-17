import Rule30.BobbinLogicBranchFeedback

/-! The free non-root labels have consecutive base-five indices.
The index of p followed by j is the little-endian value of p with
one final nonzero digit j+1. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
set_option Elab.async false

def index : Tape → Digit → Nat
  | [],j => j.val+1
  | i::p,j => 5*index p j+i.val

theorem index.positive (p : Tape) (j : Digit) : 0<index p j := by
  induction p with
  | nil => exact Nat.succ_pos _
  | cons _ _ ih => rw [index];omega

theorem index.bound {p : Tape} {j : Digit} {n : Nat} (l : p.length<n) (h : j≠4) :
    index p j<5^n := by
  induction p generalizing n with
  | nil =>
    have a : j.val<4 := (show ∀x : Digit,x≠4 → x.val<4 by decide) j h
    have e : 5^1≤5^n := Nat.pow_le_pow_right (by decide) l
    rw [index];omega
  | cons i p ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      have e := ih (Nat.lt_of_succ_lt_succ l)
      rw [Nat.pow_succ,index];omega

theorem index.covers (n k : Nat) (a : 0<k) (b : k<5^n) :
    ∃p : Tape,∃j : Digit,p.length<n ∧ j≠4 ∧ index p j=k := by
  induction n generalizing k with
  | zero => rw [Nat.pow_zero] at b;omega
  | succ n ih =>
    by_cases low : k<5
    · let j : Digit := ⟨k-1,by omega⟩
      have ne : j≠4 := fun e => by
        have u : k-1=4 := congrArg Fin.val e
        omega
      exact ⟨[],j,Nat.succ_pos _,ne,Nat.sub_add_cancel a⟩
    rw [Nat.pow_succ] at b
    obtain ⟨p,j,l,ne,e⟩ := ih (k/5) (by omega) (by omega)
    refine ⟨phase k::p,j,Nat.succ_lt_succ l,ne,?_⟩
    rw [index,e]
    change 5*(k/5)+k%5=k
    omega

def read : Nat → Tape → Nat → Digit
  | 0,w,_ => weight w
  | n+1,w,k =>
    if k=0 then weight w else if k<5 then jump (sec w (phase (k-1)))
    else read n (sec w (phase k)) (k/5)

theorem read.zero (n : Nat) (w : Tape) : read n w 0=weight w := by cases n <;> rfl

theorem read.free (w : Tape) {p : Tape} {j : Digit} {n : Nat} (l : p.length<n) (h : j≠4) :
    read n w (index p j)=labels w p j := by
  induction p generalizing n w with
  | nil =>
    cases n with
    | zero => contradiction
    | succ n =>
      have e : j.val+1<5 := (show ∀x : Digit,x≠4 → x.val+1<5 by decide) j h
      rw [read,index,if_neg (Nat.succ_ne_zero _),if_pos e,Nat.add_sub_cancel,
        (show ∀x : Digit,phase x.val=x by decide) j]
      rfl
  | cons i p ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      have d := index.positive p j
      have e : phase (5*index p j+i.val)=i := by
        apply Fin.ext
        change (5*index p j+i.val)%5=i.val
        omega
      rw [read,index,if_neg (by omega),if_neg (by omega),e,
          show (5*index p j+i.val)/5=index p j by omega,
          ih _ (Nat.lt_of_succ_lt_succ l)]
      rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
