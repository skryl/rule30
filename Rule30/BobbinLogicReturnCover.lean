import Rule30.BobbinLogicReturnEscape

/-! A finite falsification criterion independent of the sweep cost.
If a chosen phase history clears the fixed flanks but leaves any
productivity from any number of inserted units, a uniform countdown
cannot regenerate these flanks, even up to full action equivalence. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Countdown
open Action (act below rep)
open Energy (mass)
set_option Elab.async false

theorem powers {a b : Tape} (e : Same a b) (k : Nat) : Same (rep a k) (rep b k) := by
  induction k with
  | zero => exact Same.refl _
  | succ k ih => rw [rep,rep]; exact e.join ih

theorem empty {a b : Tape} (e : Same a b) (h : mass a=0) : mass b=0 := by
  obtain ⟨k,r,z⟩ := (Energy.finiteOrder a).mpr h
  exact (Energy.finiteOrder b).mp ⟨k,r,fun s => ((powers e k) s).symm.trans (z s)⟩

theorem propagated {a b d l r u s : Tape}
    (x : Same (a++d++b) (l++r)) (y : Same (a++(d++d)++b) (l++u++r))
    (q : act u (act l s)=act l s) (g : mass (below (l++r) s)=0) :
    mass (below u (act l s))=0 := by
  have j : act d (act a s)=act a s := by
    have z := (x s).trans (show act (l++r) s=act (l++u++r) s by
      rw [Action.append,Action.append,Action.append,q])
    have w := z.trans (y s).symm
    simp only [Action.append] at w
    exact (cancel (cancel w)).symm
  have e := empty (x.sectionAt s).symm g
  have a : mass (below (a++(d++d)++b) s)=0 := by
    simp only [Action.below.product,Action.append,j,Energy.mass.join] at e ⊢
    omega
  have v := empty (y.sectionAt s) a
  rw [Action.below.product,Action.below.product,Energy.mass.join,Energy.mass.join] at v
  omega

variable {f : Format} {h : Nat}

theorem guarded (c : Counts f h) (s : Tape) (e : mass (below (f.l++f.r) s)=0)
    (k : Nat) : mass (below (rep f.u k) (act f.l s))=0 := by
  let m := 5^h*(5^s.length*k)
  have q : Quiet (rep f.u m) h := repeatQuiet _ _ _
  obtain ⟨v,_,a,b,r,_⟩ := common c q
  have x := a.2
  have y := b.2
  rw [Nat.zero_add,Format.word,Format.word,rep,List.append_nil,
      Action.below.product,Action.below.product,Action.append,r] at x
  rw [Format.word,Format.word,Action.rep.add,
      Action.below.product,Action.below.product,Action.append,
      Action.below.product,Action.append,r,r] at y
  have t : act (rep f.u m) (act f.l s)=act f.l s := by
    rw [show m=5^s.length*(5^h*k) from Nat.mul_left_comm ..]
    exact repeatQuiet f _ _ _ (Action.length ..)
  have a := propagated x y t e
  have b : k≤m := Nat.le_trans
    (Nat.le_mul_of_pos_left k (Nat.pow_pos (by decide : 0<5)))
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<5)))
  obtain ⟨j,t⟩ := Nat.exists_eq_add_of_le b
  rw [t,Action.rep.add,Action.below.product,Energy.mass.join] at a
  omega

/-- A witness can give both the history before the left controller
and its image at the register. No bound on h is needed. -/
theorem witness (f : Format) (s t : Tape) (k : Nat)
    (a : act f.l s=t) (b : mass (below f.l s)=0) (d : mass (below f.r t)=0)
    (v : 0<mass (below (rep f.u k) t)) (h : Nat) : ¬Counts f h := by
  intro c
  apply Nat.ne_of_gt v
  rw [←a]
  apply guarded c
  rw [Action.below.product,Energy.mass.join,a,b,d]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Countdown
