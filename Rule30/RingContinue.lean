import Rule30.RingSparse

/-!
A program at a later doubling leaves the original row unchanged
outside disjoint finite patches. With the single-bit starter the
compiled row is again a finite starter. Its next periodic tails
therefore grow without bound on the same orbit.
-/
namespace Rule30.RingScan

def idle : Code := fun _ => skip

variable {n j : Nat} {s : Source}

theorem empty_program (d : s.Doubles n) (t : s.Trigger n j) (a : s.edge (n+1)+2≤j)
    (h m : Nat) : write (s.tape n) j (s.size n) (spread h idle) m=s.tape n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have b : spread h idle m=skip := by simp [spread,idle]
    have v := triggers d t a m
    have e (x : Tape) (i : Nat) (u : Bool) (eq : x i=u) : replace x i u=x := by
      funext k
      rw [replace]
      split
      · subst k;exact eq.symm
      rfl
    rw [write,ih,b,show skip.left=true by rfl,show skip.right=false by rfl,e _ _ _ v.one,e _ _ _ v.zero]

namespace Setup
variable (g : Setup)

theorem empty (d : g.src.Doubles n) (t : g.src.Trigger n j)
    (a : g.src.edge (n+1)+2≤j) (m : Nat) :
    g.codeword n j idle m=g.input := by
  rw [codeword,compile,encodedTape,empty_program d t a,unedited]

theorem support (d : g.src.Doubles n) (t : g.src.Trigger n j)
    (a : g.src.edge (n+1)+2≤j) (m i : Nat) (c : Code)
    (h : ∀ k<m,i<g.place n j k ∨ g.place n j k+1+2*g.pass n<i) :
    g.codeword n j c m i=g.input i := by
  conv => rhs;rw [← g.empty d t a m]
  apply g.blocks
  intro k lt lo hi
  have v := h k lt
  omega

theorem resume (n j : Nat) (c : Code) (m : Nat) :
    ∃ f : Setup,f.input=g.codeword n j c m ∧ f.start=g.start := by
  let y := g.codeword n j c m
  let b := g.place n j m+1+2*g.pass n+1
  let x := g.encodedTape n j (spread (g.strideAt n) c) (m*g.strideAt n)
  have eq (r i : Nat) (le : r≤g.pass n) (hi : b≤i) :
      passes y r i=passes g.input r i := by
    let z := g.src.tape n
    have same (k : Nat) (hk : g.place n j m+1<k) : x k=z k := by
      apply stable
      intro l lt
      have h := loc_le j (g.src.size n) (Nat.le_of_lt lt)
      unfold place spot at hk
      omega
    let u := g.pass n-r
    have rev (w : Tape) : passes (steps w (g.pass n)) r=steps w u := by
      rw [show g.pass n=u+r by unfold u;omega,steps_add,reverse_cancel]
    change passes (steps x (g.pass n)) r i=_
    conv => rhs;rw [←g.unedited n]
    rw [rev,rev]
    apply local_steps
    intro k _ h
    apply same
    unfold b at hi
    unfold u at h
    omega
  let cut := b+g.src.cut
  have q : ∀ i≥cut,passes y g.start i=false := by
    intro i h
    unfold cut at h
    rw [eq _ _ (by unfold pass;omega) (by omega),g.init,g.src.quiet _ (by omega)]
  have v : ∀ i≥cut,scan (passes y g.start) i=true := by
    intro i h
    unfold cut at h
    change passes y (g.start+1) i=true
    rw [eq _ _ (by unfold pass;omega) (by omega),passes,g.init,g.src.live _ (by omega)]
  exact ⟨⟨y,g.start,⟨_,cut,q,v⟩,rfl⟩,rfl,rfl⟩

end Setup
end Rule30.RingScan
