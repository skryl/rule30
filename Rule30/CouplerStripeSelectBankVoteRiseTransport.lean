import Rule30.CouplerStripeSelectBankVoteRiseDeadline

/-! Two computed answers are carried to the two
candidate cells at a later launch. A common eastern suffix
gives a bijection on these two bits even when evaluated at
different times. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def first (x : Row) (s k : Nat) (a : Bool) :=
  Flow.output x 31 (Depth.slot k) (start s k a) 0

def second (x : Row) (s k : Nat) (a : Bool) :=
  Flow.output x 31 (Depth.slot k) (start s k a) 1

def primary (x : Row) (t k : Nat) := right x t (Depth.slot k)
def secondary (x : Row) (t k : Nat) := right x t (Depth.slot k-1)
def target (x : Row) (t k : Nat) := right x t (Depth.slot k-2)

def test (x : Row) (t k : Nat) := primary x t k || secondary x t k

def combine (u v a b : Bool) := (u ^^ a) || (v ^^ b)

def signal (x : Row) (s k : Nat) (a v w : Bool) :=
  combine (first x s k a) (second x s k a) v w

variable {x y : Row} {k : Nat} {i : Int}

theorem same (h : Shared (i+1) x y) (s t : Nat) :
    right x s i=right y s i ↔ right x t i=right y t i := by
  have m := (Switch.Register.flip h s).trans (Switch.Register.flip h t).symm
  exact (show ∀a b c d : Bool,(a ^^ b)=(c ^^ d) → (a=b ↔ c=d) by decide) _ _ _ _ m

theorem wider (h : Shared (i+1) x y) {s : Nat} (e : right x s i=right y s i) :
    Shared (i-1+1) x y := by
  have a := (same h s 0).mp e
  rw [Switch.Register.start,Switch.Register.start] at a
  intro r l
  by_cases b : r=i
  · rw [b,a]
  exact h r (by omega)

theorem readFirst (x : Row) (s k : Nat) (a : Bool) :
    first x s k a=primary x (start s k a) k := by simp [first,primary,Flow.output,Flow.date,Flow.site]

theorem readSecond (x : Row) (s k : Nat) (a : Bool) :
    second x s k a=secondary x (follow x s k a) k := by
  simp [second,secondary,Flow.output,follow,Flow.site]

theorem common (h : Shared (Depth.slot k+1) x y) (s : Nat) (a : Bool) :
    follow x s k a=follow y s k a :=
  Flow.equalDate h _ _ _ (by unfold Flow.site;omega)

theorem transmitted (h : Shared (Depth.slot k+1) x y) (s t : Nat) (a : Bool) :
    (first x s k a=first y s k a ∧ second x s k a=second y s k a) ↔
    (primary x t k=primary y t k ∧ secondary x t k=secondary y t k) := by
  rw [readFirst,readFirst,readSecond,readSecond,common h]
  unfold primary secondary
  rw [same h (start s k a) t]
  constructor
  · rintro ⟨r,u⟩
    exact ⟨r,(same (wider h r) _ t).mp u⟩
  rintro ⟨r,u⟩
  exact ⟨r,(same (wider h r) _ t).mpr u⟩

theorem signed (h : Shared (Depth.slot k+1) x y) {t : Nat}
    (u : primary y t k=false) (v : secondary y t k=false) (s : Nat) (a : Bool) :
    test x t k=signal x s k a (first y s k a) (second y s k a) := by
  have z := transmitted h s t a
  rw [u,v] at z
  exact (show ∀p q b c j m : Bool,
    ((p=b ∧ q=c) ↔ (j=false ∧ m=false)) → (j || m)=combine p q b c by decide)
      _ _ _ _ _ _ z

end Rule30.WriteChain.Select.Bank.Vote.Rise
