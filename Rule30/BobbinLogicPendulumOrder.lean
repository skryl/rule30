import Rule30.BobbinLogicPendulumDepth

/-! Exact first exits, as opposed to a lower bound on an agreement
time. A step may be silent. At every genuine exit the new digit
distinguishes all five classes of the next factor. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pendulum
open Action (rep act below)
open Branch (rank sec)
set_option Elab.async false

theorem margin (p : Digit) (w : Tape) (t : Nat) :
    below w (List.replicate t p)=iterate p w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ',Action.below.append,ih,iterate]
    rfl

theorem stable (p : Digit) (w : Tape) (t : Nat)
    (h : act w (List.replicate t p)=List.replicate t p) : Steady p w t := by
  induction t with
  | zero => exact fun _ l => False.elim (by omega)
  | succ t ih =>
    rw [List.replicate_succ',Action.extend,margin] at h
    have a := List.append_inj_left h (Action.length ..)
    rw [a,List.append_cancel_left_eq,act,Affine.endAt] at h
    have b : p+delta p w t=p := (List.cons.inj h).1
    exact (ih a).next ((show ∀i j : Digit,i+j=i → j=0 by decide) p _ b)

theorem bound (t : Nat) : depth t≤rank t := by
  have c := Branch.cancel block (List.replicate t 2)
  rw [List.length_replicate] at c
  have h := only t _ (stable _ _ _ c)
  have l := Nat.le_of_dvd (Nat.pow_pos (by decide : 0<5)) h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<5)).mp l

theorem long (n t : Nat) (h : 5^rank t∣n+1) : Sync n t :=
  (periodic _ _).mpr (Nat.dvd_trans (Nat.pow_dvd_pow 5 (bound t)) h)

theorem depth.inc (t : Nat) : depth t≤depth (t+1) := by
  rw [depth];split <;> omega

theorem depth.mono {u t : Nat} (l : u≤t) : depth u≤depth t := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction v with
  | zero => exact Nat.le_refl _
  | succ v ih => exact Nat.le_trans ih (inc _)

def Event (k t : Nat) := depth t=k ∧ offset t≠0

variable {k l t u n : Nat} {d : Digit}

theorem Event.after (h : Event k t) : depth (t+1)=k+1 := by
  rw [depth,if_neg h.2,h.1]

theorem Event.when (h : Event k t) (g : Event l u) :
    t<u ↔ k<l := by
  constructor
  · intro a
    have p := depth.mono (show t+1≤u from a)
    rw [h.after,g.1] at p
    exact p
  intro a
  exact Nat.gt_of_not_le (fun z => by
    have p := depth.mono z
    rw [g.1,h.1] at p
    omega)

theorem Event.unit (h : Event k t) (m : Nat) (e : n+1=5^k*m) (b : ¬5∣m) :
    Alarm n t (phase m*offset t) :=
  pulse _ _ _ (by rw [modulus,h.1,e]) b h.2

theorem Alarm.spec (h : Alarm n t d) :
    ∃m,n+1=modulus t*m ∧ ¬5∣m ∧ offset t≠0 ∧ d=phase m*offset t := by
  obtain ⟨m,e⟩ := (periodic _ _).mp h.1
  have b := (signal _ _ _ e).2
  have r := (show ∀i j k : Digit,i+j=i+k → j=k by decide) _ _ _ (h.2.1.symm.trans b)
  have z := r ▸ h.2.2
  refine ⟨m,e,?_,?_,r⟩
  · intro a
    have p : phase m=0 := Fin.ext (Nat.mod_eq_zero_of_dvd a)
    exact z (by rw [p];exact (show ∀i : Digit,0*i=0 by decide) _)
  intro a
  exact z (by rw [a];exact (show ∀i : Digit,i*0=0 by decide) _)

end Rule30.ForwardLoom.Bobbin.Fifo.Pendulum
