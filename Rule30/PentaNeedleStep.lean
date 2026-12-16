import Rule30.PentaNeedleClock

/-! A head, an optional parallel mask lookup, and an arithmetic
transition. All occupied ranks below the extent remain independent. -/
namespace Rule30.Penta.Needle
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
variable {A : View} {w : Word} {b : Bool} {k : Nat}

theorem first (h : Loaded A w) : book (A 0) 0 w=⟨w.length,0⟩ := by
  have z (u : Word) (i : Nat) (e : ∀j,∀l : j<u.length,A 0 (i+j)=u[j]) :
      pack (A 0) i u=0 := by
    induction u generalizing i with
    | nil => rfl
    | cons c u ih =>
      have p : A 0 i=c := e 0 (by simp)
      rw [pack,p,if_pos rfl,Nat.zero_add]
      apply ih
      intro j l
      have f := e (j+1) (by simpa)
      rw [show i+(j+1)=i+1+j by omega,List.getElem_cons_succ] at f
      exact f
  simp [book,base,z w 0 (by simpa using h)]

theorem read (h : Counts A (k+(b::w).length)) :
    head A k (book (A 0) k (b::w))=b := by
  let t := base k (k+(b::w).length)+pack (A 0) (k+1) w
  have e : 2^(k+1) ∣ t := Nat.dvd_add
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by simp : k+1≤k+(b::w).length))
      (Nat.dvd_mul_left _ _)) (compact ..).1
  have p := h k (by simp) t e
  rw [head,book,pack]
  dsimp only
  by_cases g : b=A 0 k
  · rw [if_pos g,Nat.zero_add];exact p.1.trans g.symm
  rw [if_neg g,Nat.add_comm (2^k),←Nat.add_assoc]
  exact p.2.trans (Bool.eq_not_of_ne g).symm

theorem retained (M : Key) (k : Nat) (b : Bool) (w : Word) :
    keep k (book M k (b::w))=pack M (k+1) w := by
  have a := Nat.mod_eq_zero_of_dvd (compact M (k+1) w).1
  simp only [keep,book,Nat.add_sub_cancel_left,pack]
  rw [Nat.add_mod,a]
  simp only [Nat.add_zero,Nat.mod_mod]
  split
  · simp
  rw [Nat.mod_eq_of_lt (show 2^k<2^(k+1) by
    have := Nat.two_pow_pos k
    rw [Nat.pow_succ];omega)]
  omega

theorem masks {e : Nat} (h : Counts A e) (i : Nat) (l : i<e) :
    A (due k e) i=A 0 i :=
  (h i l _ (Nat.dvd_trans (Nat.pow_dvd_pow 2 l) (Nat.dvd_mul_left _ _))).1

theorem next (p : CTS.Program)
    (h : Counts A (k+(b::w).length+(Veil.issue p k b).length)) :
    advance p A k (book (A 0) k (b::w))=
      book (A 0) (k+1) (w++Veil.issue p k b) := by
  let v := Veil.issue p k b
  have f := read (b:=b) (w:=w) (smaller h (Nat.le_add_right ..))
  have e : k+(b::w).length=k+1+w.length := by simp;omega
  have g : pack (A (due k (k+(b::w).length+v.length))) (k+(b::w).length) v=
      pack (A 0) (k+(b::w).length) v :=
    pack_eq _ _ (fun i _ l => masks h i l)
  simp only [advance,write,f,retained]
  dsimp only [book]
  unfold v at g
  rw [g,List.length_append,pack_append,e,Nat.add_assoc (k+1) w.length]

end Rule30.Penta.Needle
