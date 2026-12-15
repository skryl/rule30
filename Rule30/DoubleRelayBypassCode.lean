import Rule30.DoubleRelayBypassImmediate

/-!
Each three binary digits form one symbol. The octal digits 5 and 6
have even parity and both end their three halvings with an odd group
count. This restores the incoming side and the common test, leaving
the prefix available as a fresh magnitude for the next symbol.
-/
namespace Rule30.Two.RelayBypass.Code
open RelayBits (Prefix parity even unequal)

def block (b : Bool) (k : Nat) := if b then 8*k+6 else 8*k+5
def front (b : Bool) (k : Nat) := if b then 4*k+3 else 4*k+2
def middle (k : Nat) := 2*k+1

def encode (k : Nat) : List Bool → Nat
  | [] => k
  | b::bs => block b (encode k bs)

theorem bounds (k : Nat) (xs : List Bool) :
    k*8^xs.length≤encode k xs ∧ encode k xs<(k+1)*8^xs.length := by
  induction xs with
  | nil => simp [encode]
  | cons b xs ih =>
    rw [List.length_cons,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc,encode,block]
    split <;> omega

theorem size (k : Nat) (xs : List Bool) : k≤encode k xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons b xs ih => rw [encode,block];split <;> omega

variable {k d w : Nat} {e b : Bool}

theorem positive (h : 0<k) (xs : List Bool) : 0<encode k xs := Nat.lt_of_lt_of_le h (size k xs)

theorem order (k : Nat) (b : Bool) :
    k<middle k ∧ middle k<front b k ∧ front b k<block b k := by
  unfold front block middle;split <;> omega

theorem halves (k : Nat) (b : Bool) :
    block b k/2=front b k ∧ front b k/2=middle k ∧ middle k/2=k := by
  unfold front block middle;split <;> omega

theorem signs (h : 0<k) (b : Bool) :
    parity (block b k)=parity k ∧ parity (front b k)=(parity k ^^ (!b)) ∧
    parity (middle k)=(!parity k) := by
  have q : parity (middle k)=(!parity k) := unequal k h
  have a : parity (front b k)=(parity k ^^ (!b)) := by
    cases b
    · rw [show front false k=2*middle k by unfold front middle;simp;omega,even,q];simp
    rw [show front true k=2*middle k+1 by unfold front middle;simp;omega,
      unequal _ (by unfold middle;omega),q];simp
  refine ⟨?_,a,q⟩
  cases b
  · rw [show block false k=2*front false k+1 by unfold front block;simp;omega,
      unequal _ (by unfold front;simp),a];simp
  rw [show block true k=2*front true k by unfold front block;simp;omega,even,a];simp

theorem sign (h : 0<k) (xs : List Bool) : parity (encode k xs)=parity k := by
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [encode,(signs (positive h xs) b).1,ih]

structure Entry (d u : Nat) : Prop where
  pre : Prefix d u
  flag : mode d u=false
  same : parity d=parity u

theorem first (h : 0<d) : Entry d d := ⟨.first h,initial _,rfl⟩

theorem path (h : 0<k) (r : Entry d (block b k)) :
    Prefix d (front b k) ∧ mode d (front b k)=b ∧
    Prefix d (middle k) ∧ mode d (middle k)=(!b) ∧ Entry d k := by
  obtain ⟨u,v,w⟩ := order k b
  obtain ⟨a,l,c⟩ := halves k b
  have p := r.pre.child (by omega)
  have q := child r.pre
  rw [a] at p q
  have i := p.child (by omega)
  have j := child p
  rw [l] at i j
  have t := i.child (by omega)
  have f := child i
  rw [c] at t f
  refine ⟨p,q.trans ?_,i,j.trans ?_,t,f.trans ?_,r.same.trans (signs h b).1⟩
  · cases b <;> simp only [block,if_true,if_false,Bool.false_eq_true] <;>
      apply Bool.eq_iff_iff.mpr <;> simp <;> omega
  · cases b <;> simp only [front,if_true,if_false,Bool.false_eq_true] <;>
      apply Bool.eq_iff_iff.mpr <;> simp <;> omega
  exact decide_eq_false (by unfold middle;omega)

theorem enters (h : 0<k) (before after : List Bool) :
    Entry (encode k (before++after)) (encode k after) := by
  have go {d : Nat} (xs : List Bool) (r : Entry d (encode k (xs++after))) : Entry d (encode k after) := by
    induction xs with
    | nil => exact r
    | cons b xs ih =>
      rw [List.cons_append,encode] at r
      exact ih (path (positive h _) r).2.2.2.2
  exact go before (first (positive h _))

theorem choices (k : Nat) (b : Bool) (p : Prefix (block b k) w) :
    w=block b k ∨ w=front b k ∨ w=middle k ∨ Prefix k w := by
  obtain ⟨a,l,c⟩ := halves k b
  cases p with
  | first => exact .inl rfl
  | deeper p =>
    rw [a] at p
    cases p with
    | first => exact .inr (.inl rfl)
    | deeper p =>
      rw [l] at p
      cases p with
      | first => exact .inr (.inr (.inl rfl))
      | deeper p => rw [c] at p;exact .inr (.inr (.inr p))

end Rule30.Two.RelayBypass.Code
