import Rule30.BobbinLogicRadixResult

/-! A fixed entering cursor for a segment. This is initially a
mathematical device. Cutting the segment after any prefix converts
it to an actual autonomous clock in the following module. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pendulum
open Action (rep)
open Branch (jump sec)
set_option Elab.async false

def iterate (p : Digit) (w : Tape) : Nat → Tape
  | 0 => w
  | t+1 => sec (iterate p w t) p

def delta (p : Digit) (w : Tape) (t : Nat) := jump (iterate p w t)

def Steady (p : Digit) (w : Tape) (t : Nat) := ∀i,i<t → delta p w i=0

def Slip (p : Digit) (w : Tape) (t : Nat) (d : Digit) :=
  Steady p w t ∧ delta p w t=d ∧ d≠0

def Locked (p : Digit) (w : Tape) := ∀t,Steady p w t

variable {p d e : Digit} {w : Tape} {u t : Nat}

theorem Steady.earlier (h : Steady p w t) (l : u≤t) : Steady p w u :=
  fun _ a => h _ (Nat.lt_of_lt_of_le a l)

theorem Steady.next (h : Steady p w t) (a : delta p w t=0) : Steady p w (t+1) := by
  intro i l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|b
  · exact a
  exact h _ b

theorem Steady.copies (h : Steady p w t) (n : Nat) :
    iterate p (rep w n) t=rep (iterate p w t) n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate,iterate,ih (h.earlier (Nat.le_succ _))]
    exact Branch.sec.rep (Radix.transparent.mpr (h _ (Nat.lt_succ_self _))) _ _

theorem Steady.scale (h : Steady p w t) (n : Nat) :
    delta p (rep w n) t=phase n*delta p w t := by
  unfold delta
  rw [h.copies,Radix.jumpCopies]

theorem Steady.multiple (h : Steady p w t) (n : Nat) : Steady p (rep w n) t := by
  intro i l
  rw [(h.earlier (Nat.le_of_lt l)).scale,h _ l]
  exact (show ∀x : Digit,x*0=0 by decide) _

theorem Steady.five (h : Steady p w t) : Steady p (rep w 5) (t+1) := by
  apply (h.multiple _).next
  rw [h.scale]
  exact (show ∀x : Digit,phase 5*x=0 by decide) _

theorem nonzero (n : Nat) (a : ¬5∣n) : phase n≠0 := by
  intro h
  exact a (Nat.dvd_of_mod_eq_zero (congrArg Fin.val h))

theorem Slip.unit (h : Slip p w t d) (n : Nat) (a : ¬5∣n) :
    Slip p (rep w n) t (phase n*d) := by
  refine ⟨h.1.multiple _,by rw [h.1.scale,h.2.1],?_⟩
  exact (show ∀x y : Digit,x≠0 → y≠0 → x*y≠0 by decide) _ _ (nonzero n a) h.2.2

theorem Slip.unique (h : Slip p w t d) (g : Slip p w u e) : t=u ∧ d=e := by
  have f (l : t<u) := h.2.2 (h.2.1.symm.trans (g.1 _ l))
  have b (l : u<t) := g.2.2 (g.2.1.symm.trans (h.1 _ l))
  have z : t=u := Nat.le_antisymm (Nat.le_of_not_gt b) (Nat.le_of_not_gt f)
  subst u;exact ⟨rfl,h.2.1.symm.trans g.2.1⟩

theorem first (p : Digit) (w : Tape) (t : Nat) :
    Steady p w t ∨ ∃u d,u<t ∧ Slip p w u d := by
  induction t with
  | zero => exact Or.inl (fun _ l => False.elim (by omega))
  | succ t ih =>
    rcases ih with h|⟨u,d,l,a⟩
    · by_cases b : delta p w t=0
      · exact Or.inl (h.next b)
      exact Or.inr ⟨t,_,Nat.lt_succ_self _,h,rfl,b⟩
    exact Or.inr ⟨u,d,by omega,a⟩

theorem alternatives (p : Digit) (w : Tape) :
    Locked p w ∨ ∃t d,Slip p w t d := by
  by_cases h : ∃t d,Slip p w t d
  · exact Or.inr h
  left;intro t
  rcases first p w t with u|⟨i,d,_,g⟩
  · exact u
  exact (h ⟨i,d,g⟩).elim

end Rule30.ForwardLoom.Bobbin.Fifo.Pendulum
