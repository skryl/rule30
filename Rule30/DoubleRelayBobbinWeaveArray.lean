import Rule30.DoubleRelayBobbinWeaveArrayScan

/-! The list-level prefix, broadcast and expansion interface used by
the doubling scan. All indices here are zero based. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Index

variable {α β : Type}

def «prefix» (a : α → Bool) (b : Bool → α → β) (u : List α) := (relay a b false u).2

def parity (a : α → Bool) (u : List α) := xorCount a u

theorem prefix_map (n d : Nat) (x : Nat → α) (a : α → Bool) (b : Bool → α → β)
    (h : ∀i<2^n,a (x i)=active d i) (l : d<n) :
    Index.prefix a b (array (2^n) x)=array (2^n) (fun i => b (!i.testBit d) (x i)) :=
  congrArg Prod.snd (relay_power n d x a b h l)

theorem total (n d : Nat) (x : Nat → α) (a : α → Bool)
    (h : ∀i<2^n,a (x i)=active d i) (l : d<n) :
    parity a (array (2^n) x)=false := by
  rw [parity,xorCount,←relay_count a (fun p _ => p),relay_power n d _ _ _ h l]

theorem onehot (n m : Nat) (x : Nat → α) (a : α → Bool) (b : Bool)
    (h : ∀i<n,a (x i)=(decide (i=m) && b)) (l : m<n) :
    parity a (array n x)=b ∧ (array n x).any a=b ∧
    ((array n x).filter a).length≤1 := by
  obtain ⟨p,q,r⟩ := single_count n m x a b h
  simp only [decide_eq_true l,Bool.true_and] at p q r
  exact ⟨p,q,by rw [r];cases b <;> decide⟩

theorem midpoint (k : Nat) :
    (2^k : Nat)<2^(k+1) := by rw [Nat.pow_succ];have := Nat.two_pow_pos k;omega

theorem midpoint_bit (k d : Nat) (l : d<k+1) :
    parity (fun i => decide (i=2^k) && i.testBit d) (array (2^(k+1)) id)=
      decide (d=k) := by
  have h (i : Nat) (_ : i<2^(k+1)) :
      (decide (id i=2^k) && (id i).testBit d)=(decide (i=2^k) && decide (d=k)) := by
    by_cases e : i=2^k
    · subst i;rw [id_eq,last _ _ l]
    simp [e]
  exact (onehot _ _ id (fun i => decide (i=2^k) && i.testBit d) _ h (midpoint k)).1

theorem refresh (n d : Nat) (l : d<n) :
    Index.prefix id (fun p b => b && p) (array (2^n) (active d))=
      array (2^n) (active (d+1)) := by
  rw [prefix_map n d (active d) id _ (fun _ _ => rfl) l]
  exact array_ext _ _ _ (fun i _ => (active_next d i).symm)

end Rule30.DoubleRelay.Bobbin.Weave.Index
