import Rule30.TrackChimeSnapCode

/-! The pulse label carries both the command and the cyclic phase.
For the fixed five-rule system the label is one residue modulo 15.
No phase or command is held in the writer. -/
namespace Rule30.TrackChime.Snap
open HiddenTile.Ivy.Fifo (Word line cursor)
set_option Elab.async false
set_option maxHeartbeats 300000

variable (p : CTS.Program) (w : Word)

def modulus := 3*p.size
theorem positive : 0<modulus p := Nat.mul_pos (by decide) p.positive

def color (j : Nat) : Fin (modulus p) :=
  ⟨(j+modulus p-(Sieve.base p w 0%modulus p))%modulus p,Nat.mod_lt _ (positive p)⟩

def inc (a : Fin (modulus p)) : Fin (modulus p) :=
  ⟨(a.val+1)%modulus p,Nat.mod_lt _ (positive p)⟩

theorem nextColor (j : Nat) : inc p (color p w j)=color p w (j+1) := by
  have h := Nat.mod_lt (Sieve.base p w 0) (positive p)
  apply Fin.ext
  simp only [inc,color,Nat.mod_add_mod]
  congr 1
  omega

def label (n : Nat) : Nat → Fin (modulus p)
  | 0 => color p w 0
  | u+1 =>
    if (Sieve.lamp p w n u).seen then inc p (label n u) else label n u

def mode (a : Fin (modulus p)) : Fin p.size :=
  ⟨a.val/3,by have := a.isLt;unfold modulus at this;omega⟩

def decode (a : Fin (modulus p)) : Option Bool :=
  if a.val%3=0 then none else some (decide (a.val%3=2))

theorem band (n u v : Nat) (l : u≤v)
    (h : ∀k,u≤k → k<v → Sieve.marked (Cone.row p w) (Sieve.rim p w) n k≠true) :
    label p w n v=label p w n u := by
  induction v with
  | zero => rw [show u=0 by omega]
  | succ v ih =>
    by_cases z : u=v+1
    · rw [z]
    rw [label,if_neg (show (Sieve.lamp p w n v).seen≠true from h v (by omega) (by omega)),ih (by omega) (fun k a b => h k a (by omega))]

theorem counted (n j : Nat) (z : 2^j≤n) :
    label p w n ((Sieve.field p w).distance j)=color p w j := by
  have e := Sieve.unit p w
  induction j with
  | zero =>
    have f (k : Nat) (_ : 0≤k) (l : k<(Sieve.field p w).distance 0) : Sieve.marked (Sieve.field p w).x (Sieve.field p w).d n k≠true := by
      intro m
      obtain ⟨i,_,v⟩ := (Sieve.prior e).mp m
      by_cases b : i=0
      · rw [b] at v;omega
      have := Sieve.strict (Sieve.field p w) (show 0<i by omega)
      omega
    rw [band _ _ _ _ _ (Nat.zero_le _) f]
    rfl
  | succ j ih =>
    have s : 2^j<n := by
      rw [Nat.pow_succ] at z
      have := Nat.two_pow_pos j
      omega
    have a := Sieve.strict (Sieve.field p w) (Nat.lt_succ_self j)
    have f (k : Nat) (b : (Sieve.field p w).distance j+1≤k) (l : k<(Sieve.field p w).distance (j+1)) :
        Sieve.marked (Sieve.field p w).x (Sieve.field p w).d n k≠true := by
      intro m
      obtain ⟨i,_,v⟩ := (Sieve.prior e).mp m
      by_cases q : i=j
      · rw [q] at v;omega
      by_cases r : i=j+1
      · rw [r] at v;omega
      by_cases t : i<j
      · have := Sieve.strict (Sieve.field p w) t;omega
      have := Sieve.strict (Sieve.field p w) (show j+1<i by omega)
      omega
    have h : (Sieve.lamp p w n ((Sieve.field p w).distance j)).seen=true :=
      (Sieve.prior e).mpr ⟨j,s,rfl⟩
    rw [band _ _ _ _ _ a f,label,if_pos h,ih (by omega),nextColor]

theorem fields (i : Nat) (b : Option Bool) :
    let c := color p w (Sieve.base p w i+depth b)
    mode p c=cursor p i ∧ decode p c=b := by
  have r := Nat.mod_add_div (Sieve.base p w 0) (modulus p)
  have d : depth b<3 := by cases b with
    | none => decide
    | some q => cases q <;> decide
  have e : (color p w (Sieve.base p w i+depth b)).val=3*(i%p.size)+depth b := by
    have j := Nat.mod_add_div i p.size
    have k := Nat.mod_lt i p.positive
    have m := Nat.mod_lt (Sieve.base p w 0) (positive p)
    have y : Sieve.base p w i+depth b+modulus p-Sieve.base p w 0%modulus p=
        (3*(i%p.size)+depth b)+modulus p*((Sieve.base p w 0)/modulus p+1+i/p.size) := by
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,show modulus p*(i/p.size)=3*(p.size*(i/p.size)) from
        Nat.mul_assoc 3 _ _]
      have a : Sieve.base p w i=Sieve.base p w 0+3*i := by unfold Sieve.base;omega
      omega
    simp only [color,y,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by unfold modulus;omega)
  constructor
  · apply Fin.ext
    simp only [mode,e,cursor]
    omega
  simp only [decode,e]
  cases b with
  | none => simp [depth]
  | some q => cases q <;> simp [depth] <;> omega

end Rule30.TrackChime.Snap
