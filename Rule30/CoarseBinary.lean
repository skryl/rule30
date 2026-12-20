import Rule30.CoarseSixteen

/-! A binary projection commuting with the usual m-tick,
three-supercell update gives deterministic labels at drift zero.
The explicit size cap nine is for positive certificates only. -/
namespace Rule30.Coarse
open Arithmetic (Tape)
open BlockTrace (Local window)

variable {m : Nat}

variable {f : Rule} {label : Tape → Bool}

def Projects (f : Rule) (m : Nat) (label : Tape → Bool) (target : Rule) : Prop :=
  ∀ (x : Row) (i : Int),
    label (window (run f x m) i)=target
      (label (window x (i-m))) (label (window x i)) (label (window x (i+m)))

def Binary (f : Rule) : Prop :=
  ∃ (m : Nat) (label : Tape → Bool) (target : Rule),
    2≤m ∧ m≤9 ∧ Local m label ∧ (∃x y,label x≠label y) ∧ Projects f m label target

theorem Projects.factors {target : Rule} (h : Projects f m label target) :
    Determines f m m 0 label := by
  intro x y e k
  have l := e (k-1)
  have r := e (k+1)
  rw [Int.sub_mul,Int.one_mul,←Int.add_sub_assoc] at l
  rw [Int.add_mul,Int.one_mul,←Int.add_assoc] at r
  rw [h,h,l,r,e k]

/-- A nonconstant two-label projection, with no upper bound on m. -/
def Reducible (f : Rule) : Prop :=
  ∃ (m : Nat) (label : Tape → Bool) (target : Rule),
    2≤m ∧ Local m label ∧ (∃x y,label x≠label y) ∧ Projects f m label target

theorem Binary.reducible (h : Binary f) : Reducible f := by
  obtain ⟨m,d,a,lo,_,l,n,r⟩ := h
  exact ⟨m,d,a,lo,l,n,r⟩

theorem Rigid.no_reduction (h : Rigid f) : ¬Reducible f := by
  rintro ⟨m,label,b,lo,loc,⟨x,y,ne⟩,e⟩
  rcases h (by omega) loc e.factors with a|a
  · exact ne (a x y)
  let u : Tape := fun _ => false
  let v : Tape := fun _ => true
  let w : Tape := fun i => decide (i=0)
  have uv : label u≠label v := fun q => Bool.false_ne_true (a _ _ q 0 (by omega))
  have uw : label u≠label w := fun q => Bool.false_ne_true (a _ _ q 0 (by omega))
  have vw : label v≠label w := fun q => (Ne.symm Bool.false_ne_true) (a _ _ q 1 (by omega))
  exact vw ((negated uv.symm).trans (negated uw.symm).symm)

theorem Rigid.no_binary (h : Rigid f) : ¬Binary f :=
  fun b => h.no_reduction b.reducible

/-- Checking that the two intervening bits can be set to zero
in the two-tick equation suffices for the affine cases. -/
def second (f : Rule) (a b c d e : Bool) : Bool :=
  f (f a b c) (f b c d) (f c d e)

def Skip (f : Rule) : Prop :=
  ∀a b c d e,second f a b c d e=second f a false c false e

instance (f : Rule) : Decidable (Skip f) := by unfold Skip;infer_instance

theorem Skip.binary (h : Skip f) : Binary f := by
  refine ⟨2,fun x => x 0,fun a c e => second f a false c false e,
    by decide,by decide,fun _ _ e => e 0 (by decide),⟨fun _ => false,fun _ => true,by decide⟩,?_⟩
  intro x i
  have eq := h (x (i-2)) (x (i-1)) (x i) (x (i+1)) (x (i+2))
  simpa only [window,run,second,Int.natCast_zero,Int.sub_zero,
    show i-1-1=i-2 by omega,show i-1+1=i by omega,show i+1-1=i by omega,
    show i+1+1=i+2 by omega] using eq

end Rule30.Coarse
