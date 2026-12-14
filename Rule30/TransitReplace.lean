import Rule30.TransitSampleTable

/-!
A freely controlled action can independently replace the output
of each of the 2^d experiments. The modified action and the saved
old outputs determine both the original action and every replacement.
-/
namespace Rule30.Transit.Experiments
open Arithmetic StripBits
open Controlled.Exact (Admissible no_last)
open Controlled.Exact.Codes (numeric countBits indexWord index_all row_all mask mask_signature mask_tri)

def correction (m d : Nat) (x : X) (w : Word) (c j : Nat) : Controlled.Test := fun z =>
  if j ≤ d then false else
    out m d x w (number z d) (m+d-j) ^^ sample m c (number z d) (m+d-j)

def replace (m d : Nat) (x : X) (w : Word) (c : Nat) : Transform := fun z j =>
  scan w z j ^^ correction m d x w c j z

theorem legal (m d : Nat) (x : X) (w : Word) (c j : Nat) :
    Admissible j (correction m d x w c j) := by
  by_cases le : j ≤ d
  · have e : correction m d x w c j = fun _ => false := by
      funext z
      rw [correction,if_pos le]
    rw [e]
    exact Controlled.Exact.zero _
  cases j with
  | zero => omega
  | succ j =>
    apply no_last
    intro a b e
    have q : number a d = number b d := numeric.mpr (fun i hi => e _ (by omega))
    rw [correction,correction,q]

theorem code (m d : Nat) (x : X) (w : Word) (c : Nat) :
    ∃ j, j < 2^(countBits (width m d)) ∧
      ∀ z, Agree (width m d) (scan (indexWord (width m d) j) z) (replace m d x w c z) := by
  let n := width m d
  obtain ⟨a,e⟩ := row_all n (correction m d x w c) (fun i _ => legal _ _ _ _ _ _)
  obtain ⟨u,_,h⟩ := (Controlled.Exact.classification (mask_tri (packet w) a)).mp
    (mask_signature (Controlled.Exact.recorded n w) a)
  obtain ⟨j,l,g⟩ := index_all n u
  refine ⟨j,l,fun z i hi => ?_⟩
  rw [g z i hi,h z i hi,Controlled.Exact.Codes.mask,e i hi,replace]

theorem replaced {m d c b : Nat} {x : X} {w : Word} (j : Nat) (lt : j < m)
    (pos : b < 2^d) :
    replace m d x w c (input m d x b) (m+d-j) = sample m c b j := by
  rw [replace,correction,if_neg (by omega),addr pos,show m+d-(m+d-j)=j by omega,out,
    ← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem undo {m d c k : Nat} {x y : X} {u v : Word} (h : Block m x y)
    (a : PhysicalWord u) (b : PhysicalWord v)
    (lu : c < 2^(m*2^d)) (lv : k < 2^(m*2^d))
    (eq : ∀ z, Agree (width m d) (replace m d x u c z) (replace m d x v k z))
    (s : store m d x y u = store m d x y v) :
    c=k ∧ Equivalent (width m d) u v := by
  have same : c=k := by
    apply sample_eq lu lv
    intro j hj i hi
    have e := eq (input m d x j) (m+d-i) (by unfold width;omega)
    rwa [replaced i hi hj,replaced i hi hj] at e
  refine ⟨same,fun z j hj => ?_⟩
  have act := eq z j hj
  rw [replace,replace,same] at act
  have e : correction m d x u k j z = correction m d x v k j z := by
    rw [correction,correction]
    by_cases l : j ≤ d
    · rw [if_pos l,if_pos l]
    rw [if_neg l,if_neg l,store_equal h a b s (number z d) (small _ _) (m+d-j)
      (by unfold width at hj;omega)]
  rw [e] at act
  exact (show ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → a=b by decide) _ _ _ act

end Rule30.Transit.Experiments
