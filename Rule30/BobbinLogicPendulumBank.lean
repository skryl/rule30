import Rule30.BobbinLogicPendulumBranch

/-! After the second cut the entire residue word has no flanks.
It remains a literal repetition at every synchronized date. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pendulum.Tap
open Branch (jump sec)
open Action (rep)
set_option Elab.async false

def row : Tape := [4,4,0,2,3]

theorem initialBank (n : Nat) : state n=⟨3,rep row (n+1)⟩ := by
  have a (m : Nat) : tail m++tag=rep row (m+1) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change row++(tail m++tag)=_
      rw [ih,←Action.rep]
  rw [state,a]

theorem path (p : Digit) (w : Tape) (t : Nat)
    (h : ∀i,i≤t → (turns ⟨p,w⟩ i).write=p) :
    Steady p w t ∧ turns ⟨p,w⟩ t=⟨p,iterate p w t⟩ := by
  induction t with
  | zero => exact ⟨fun _ a => False.elim (by omega),rfl⟩
  | succ t ih =>
    obtain ⟨g,e⟩ := ih (fun _ a => h _ (Nat.le_trans a (Nat.le_succ _)))
    have a := h (t+1) (Nat.le_refl _)
    rw [turns,e] at a ⊢
    change (send p (iterate p w t)).write=p at a
    refine ⟨g.next ?_,?_⟩
    · rw [Affine.endAt] at a
      exact (show ∀i j : Digit,i+j=i → j=0 by decide) _ _ a
    rw [iterate,turn,sec]
    exact (show ∀s : State,s.write=p → s=⟨p,s.ones⟩ from
      fun ⟨_,_⟩ q => by simp only at q;rw [←q]) _ a

def batch (t : Nat) := iterate 3 (rep row (modulus t)) t

theorem reference (t : Nat) :
    Steady 3 (rep row (modulus t)) t ∧
      turns (state (modulus t-1)) t=⟨3,batch t⟩ := by
  have p : modulus t-1+1=modulus t :=
    Nat.sub_add_cancel (Nat.pow_pos (by decide : 0<5))
  have h := (periodic t (modulus t-1)).mpr (by rw [p];exact Nat.dvd_refl _)
  have e (i : Nat) (l : i≤t) : (turns (state (modulus t-1)) i).write=3 :=
    right (n:=modulus t-1) (t:=i) (fun _ a => h _ (Nat.le_trans a l))
  simp only [initialBank,p] at e ⊢
  exact path _ _ _ e

theorem bank (t n m : Nat) (e : n+1=modulus t*m) :
    turns (state n) t=⟨3,rep (batch t) m⟩ := by
  have h := (periodic t _).mpr ⟨m,e⟩
  have a (i : Nat) (l : i≤t) : (turns (state n) i).write=3 :=
    right (t:=i) (fun _ b => h _ (Nat.le_trans b l))
  rw [initialBank,e,Action.rep.mul] at a ⊢
  rw [(path _ _ _ a).2,(reference t).1.copies]
  rfl

theorem batch.shift (t : Nat) : jump (batch t)=offset t := by
  have p : modulus t-1+1=modulus t :=
    Nat.sub_add_cancel (Nat.pow_pos (by decide : 0<5))
  have h := (periodic t (modulus t-1)).mpr (by rw [p];exact Nat.dvd_refl _)
  have a := write _ _ h
  rw [turns,(reference t).2,p,←Nat.mul_one (modulus t),(multiple _ _).2] at a
  change (send 3 (batch t)).write=_ at a
  rw [Affine.endAt] at a
  exact (show ∀i j : Digit,3+i=3+phase 1*j → i=j by decide) _ _ a

theorem batch.next (t : Nat) :
    batch (t+1)=sec (if jump (batch t)=0 then batch t else rep (batch t) 5) 3 := by
  rw [shift]
  unfold batch
  rw [modulus.succ]
  split
  · rfl
  rw [Action.rep.mul,iterate,(reference t).1.copies]

end Rule30.ForwardLoom.Bobbin.Fifo.Pendulum.Tap
