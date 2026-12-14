import Rule30.WatchVaultDecisive

/-!
A returning left side and one changing bit force the words on the
right to keep changing. The bound for a given lag does not depend on
how long the orbit has been running.
-/
namespace Rule30.Watched.Control.Motion.Vault

open FeedRail
open Diagonal.Packets.Spatial

private theorem repeats_frame {r : Row} {i : Int} {p t w : Nat}
    (h : ∀ j ≤ i+t,r (j-p)=r j) :
    frame r t w (i-p)=frame r t w i := by
  let l := i-w-t
  have y : Diagonal.Packets.Ground.right r t (l-p)=Diagonal.Packets.Ground.right r t l := by
    apply cone
    intro k e
    rw [show l-↑p+↑k=l+↑k-↑p by omega]
    exact h _ (by unfold l;omega)
  rw [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,show l-↑p+↑t=i-↑p-↑w by unfold l;omega,
    show l+↑t=i-↑w by unfold l;omega] at y
  exact y

private theorem repeat_agrees {r q : Row} {p : Nat} {a : Int}
    (pos : 0<p) (low : ∀ i≤0,r i=q i)
    (u : ∀ i≤a,r (i-p)=r i) (v : ∀ i≤a,q (i-p)=q i) :
    ∀ i≤a,r i=q i := by
  have aux : ∀ n : Nat, ∀ i≤a,i≤n → r i=q i := by
    intro n
    induction n with
    | zero => intro i _ e;exact low i (by omega)
    | succ n ih =>
      intro i e f
      rw [←u i e,←v i e]
      exact ih _ (by omega) (by omega)
  intro i hi
  exact aux i.toNat i hi (by omega)

def horizon (t T W i : Nat) := T+W+2^(2*T)+i+t

/-- If one step preserves all sites through zero and changes site i,
a later translated row cannot agree on this whole interval. -/
theorem no_return {r : Row} {t w T W i : Nat}
    (pos : 0<T) (fit : W≤T) (low : ∀ j≤0,r j=frame r t w j)
    (change : r i≠frame r t w i) :
    ¬∀ j≤↑(horizon t T W i),r j=frame r T W j := by
  intro same
  let a : Int := ↑(2^(2*T):Nat)+↑i+↑t
  have f : Determined r a (2*T) := by
    apply determines (s:=0) (d:=T+W) (t:=T) (by omega) (by omega)
    intro j e
    have g := same (j+↑(T+W:Nat)) (by unfold a horizon at *;omega)
    rw [frame,shift,show j+↑(T+W:Nat)-↑W=j+↑T by omega] at g
    rw [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,run,Int.natCast_zero,Int.add_zero]
    exact g.symm
  obtain ⟨s,p,gt,bound,h⟩ := f.repeats
  have m : ∀ j≤(↑(i+t:Nat):Int),r (j-p)=r j := by
    intro j e
    exact h j (by unfold a;omega)
  apply change
  apply repeat_agrees (a:=↑i) gt low _ _ _ (by omega)
  · intro j hj;exact m j (by omega)
  · intro j hj
    apply repeats_frame
    intro l hl
    exact m l (by omega)

end Rule30.Watched.Control.Motion.Vault
