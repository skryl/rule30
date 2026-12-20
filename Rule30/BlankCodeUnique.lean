import Rule30.BlankCodeForms
import Rule30.BlankCodeExactSpan

/-!
Late repetitions are rigid. In the range 2t > B there can be
only two initial words of any given span up to translation.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

namespace PairWord

theorem possible (f : Whole x b c) (age : 17≤t) (late : c-b+1<2*(t:Int))
    (a : Repeated (run x t) (b-↑t)) :
    (∃n : Nat, c-b+1=3*↑n+2 ∧ (fun j => x (b+j))=Equality.seed n ∧ 2*(t:Int)≤c-b+5) ∨
    (∃n : Nat, c-b+1=6*↑n+17 ∧ (fun j => x (b+j))=second n ∧ 2*(t:Int)≤c-b+3) := by
  obtain ⟨i,d,p,h,z,q⟩ := a.twins f age late
  rcases q.possibilities f p h with ⟨w,k,r⟩|⟨w,k,r⟩
  · let n := (c-b+1).toNat/3
    have e : c-b+1=3*↑n+2 := by unfold n;omega
    refine Or.inl ⟨n,e,recover f (Equality.edges n).finite ?_,by omega⟩
    intro j
    have u := shape (f.after 7) p h q w j
    rw [firstSeven (by omega),show 3*(n:Int)+4=i by omega]
    exact u
  let n := ((c-b+1).toNat-17)/6
  have e : c-b+1=6*↑n+17 := by unfold n;omega
  refine Or.inr ⟨n,e,recover f (secondSpan n).finite ?_,by omega⟩
  intro j
  have u := shape (f.after 7) p h q w j
  rw [secondSeven (by omega),show 6*(n:Int)+18=i by omega]
  exact u

def starts (i j : Int) := j=0 ∨ j=i

theorem separated {w : Nat} {gap : Nat} (a : 0<m) (p : w<2^m)
    (g : (m:Int)+↑gap≤i) (h : ∀r, x (b+r)=pattern w i r) :
    Separated x b gap := by
  have apart : Apart (m+gap) (starts i) := by
    intro j k u v z
    unfold starts at u v
    omega
  have within (u : Int) (z : tile w u=true) : 0≤u ∧ u<↑m := by
    unfold tile at z
    split at z
    · by_cases l : u<↑m
      · omega
      have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le p
        (Nat.pow_le_pow_right (by decide) (show m≤u.toNat by omega)))
      rw [off] at z
      contradiction
    contradiction
  have blank (u : Int) (l : u<0 ∨ ↑m≤u) : tile w u=false := by
    cases e : tile w u
    · rfl
    have := within u e
    omega
  refine ⟨starts i,⟨i,by omega,Or.inr rfl⟩,m,a,⟨Or.inl rfl,apart.weaken (by omega),?_,?_⟩,apart⟩
  · intro j v k lo hi
    rcases v with rfl|rfl
    · rw [Int.add_zero,Bool.true_and]
    rw [Int.add_assoc,h,h,pattern,pattern,blank (j+k) (by omega),
      blank (k-j) (by omega),show j+k-j=k by omega,Bool.false_or,Bool.or_false,Bool.true_and]
  intro r z
  rw [h,pattern,Bool.or_eq_true] at z
  rcases z with z|z
  · have := within r z
    exact ⟨0,Or.inl rfl,by omega,by omega⟩
  have := within (r-i) z
  exact ⟨i,Or.inr rfl,by omega,by omega⟩

end PairWord

end Rule30.BlankCode
