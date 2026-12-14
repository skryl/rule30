import Rule30.DiagonalBlocks

/-!
A speed bound for a single diagonal input. If two equal runs occur in
the output of k passes, the old words underneath their interiors have
to agree. The chosen keys and the number of passes may depend on all
the input data. There is no assumption of a finite-state controller.
-/
namespace Rule30.Diagonal.Sections

theorem undo_equal {u v : Tape} {i j : Nat} (a b : List Key)
    (len : a.length=b.length) (left : a.length≤i) (right : a.length≤j)
    (same : ∀ t≤a.length, u (i-t)=v (j-t)) :
    reverseKeys a u i=reverseKeys b v j := by
  induction a generalizing b u v with
  | nil =>
    cases b with
    | nil => exact same 0 (by omega)
    | cons => simp at len
  | cons k ks ih =>
    cases b with
    | nil => simp at len
    | cons l ls =>
      simp only [List.length_cons,Nat.succ.injEq] at len left right same
      rw [reverseKeys,reverseKeys]
      refine ih ls len (by omega) (by omega) ?_
      intro t ht
      rw [show i-t=i-(t+1)+1 by omega,show j-t=j-(t+1)+1 by omega,dec,dec,
        show i-(t+1)+1=i-t by omega,show j-(t+1)+1=j-t by omega,same _ ht.step,
        same (t+1) (by omega)]

theorem interior {u v : Tape} {s t i : Nat} {a b : List Key}
    (len : a.length=b.length) (far : a.length≤i)
    (same : ∀ j≤i, applyKeys a u (s+j)=applyKeys b v (t+j)) :
    u (s+i)=v (t+i) := by
  have h : ∀ x≤a.length, applyKeys a u (s+i-x)=applyKeys b v (t+i-x) := by
    intro x hx
    rw [show s+i-x=s+(i-x) by omega,show t+i-x=t+(i-x) by omega]
    exact same _ (by omega)
  have e := undo_equal a b len (by omega) (by omega) h
  rwa [(invert _ _).1,(invert _ _).1] at e

namespace Blocks
variable {Q D : Type} (g : Blocks Q D)

/-- n full copies of one symbol, beginning at an arbitrary digit. -/
def copies (u : Tape) (s n : Nat) (d : D) : Prop :=
  ∀ i < g.width*n, u (s+i)=g.code d (i%g.width)

/-- Two runs of dissimilar old symbols become the same new run.
The output code can even differ from the input code. -/
theorem delay {u : Tape} {s t n : Nat} {a b : D} {ks : List Key}
    (ha : g.copies u s (n+1) a) (hb : g.copies u t (n+1) b) (ne : a≠b)
    (same : ∀ j<g.width*(n+1), applyKeys ks u (s+j)=applyKeys ks u (t+j)) :
    g.width*n<ks.length := by
  apply Classical.byContradiction
  intro lo
  apply ne
  apply g.separate
  intro i hi
  have lt : g.width*n+i<g.width*(n+1) := by rw [Nat.mul_succ];omega
  have eq := interior (i:=g.width*n+i) (a:=ks) (b:=ks) (s:=s) (t:=t) (u:=u) (v:=u)
    rfl (by omega) (fun j hj => same j (by omega))
  rw [ha _ lt,hb _ lt,Nat.mul_add_mod,Nat.mod_eq_of_lt hi] at eq
  exact eq

/-- Increment 1^(n+1) 0 0^(n+1) in little-endian order. Both outer
runs must become zeros. The middle bit is left unrestricted here. -/
theorem increment (g : Blocks Q Bool) {u : Tape} {s n : Nat} {ks : List Key}
    (ones : g.copies u s (n+1) true)
    (zeros : g.copies u (s+g.width*(n+2)) (n+1) false)
    (low : g.copies (applyKeys ks u) s (n+1) false)
    (high : g.copies (applyKeys ks u) (s+g.width*(n+2)) (n+1) false) :
    g.width*n<ks.length :=
  g.delay ones zeros (by decide) (fun j hj => (low _ hj).trans (high _ hj).symm)

end Blocks
end Rule30.Diagonal.Sections
