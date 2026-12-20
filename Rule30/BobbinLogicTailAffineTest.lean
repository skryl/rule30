import Rule30.BobbinLogicRadixResult
import Rule30.BobbinLogicReturnSample

/-! A bounded asynchronous meeting test for arbitrary unary registers.
The two source runs may use different numbers of sweeps. Their meeting
times can depend on the multiplicity. No cursor history is prescribed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.AffineTest
open Action (rep)
open Radix (Register)
set_option Elab.async false

variable {u v a b c d : Tape} {k l h : Nat}

/-- Conjugacy of positive powers already holds for one copy. -/
theorem root {a : Tape} (e : rep u (h+1)++a=a++rep v (h+1)) : u++a=a++v := by
  have len : u.length=v.length := by
    have x := congrArg List.length e
    simp only [List.length_append,Radix.repeatLength] at x
    apply Nat.eq_of_mul_eq_mul_right (show 0<h+1 by omega)
    omega
  by_cases z : u.length=0
  · have x := List.eq_nil_of_length_eq_zero z
    have y := List.eq_nil_of_length_eq_zero (len.symm.trans z)
    simp [x,y]
  have g := e
  rw [rep,List.append_assoc] at g
  rcases List.append_eq_append_iff.mp g with ⟨w,r,_⟩|⟨w,r,_⟩
  · have m : w.length<a.length := by rw [r,List.length_append];omega
    rw [r,←List.append_assoc,←rep.back,rep,List.append_assoc,List.append_assoc] at e
    have f := root (List.append_cancel_left e : rep u (h+1)++w=w++rep v (h+1))
    rw [r,List.append_assoc u w,f]
  have f : (a++w)++a=a++(w++a) := List.append_assoc ..
  rw [r,Sample.conjugate f] at e
  have x := List.append_cancel_left e
  rw [rep] at x
  conv at x => rhs; rw [rep]
  have g : w++a=v := List.append_inj_left x (by
    rw [r,List.length_append] at len
    rw [List.length_append];omega)
  rw [r,f,g]
termination_by a.length

private theorem right (t : k<l)
    (e : rep u k++a=c++(rep v k++d)) (g : rep u l++a=c++(rep v l++d)) (n : Nat) :
    rep u n++a=c++(rep v n++d) := by
  obtain ⟨m,s⟩ := Nat.exists_eq_add_of_lt t
  rw [show l=m+1+k by omega,rep.add u (m+1) k,rep.add v (m+1) k,List.append_assoc,e] at g
  have f : rep u (m+1)++c=c++rep v (m+1) := by
    apply List.append_cancel_right (bs:=rep v k++d)
    simpa only [List.append_assoc] using g
  have p := root f
  have z : a=c++d := by
    apply List.append_cancel_left (as:=rep u k)
    rw [e,←List.append_assoc (rep u k),Sample.conjugate p,List.append_assoc]
  rw [z,←List.append_assoc,Sample.conjugate p,List.append_assoc]

/-- The two successful samples may be arbitrarily far apart.
The locations of the repeated blocks on both sides may differ. -/
theorem extend (t : k<l)
    (e : a++rep u k++b=c++rep v k++d) (g : a++rep u l++b=c++rep v l++d) (n : Nat) :
    a++rep u n++b=c++rep v n++d := by
  rw [List.append_assoc,List.append_assoc] at e g ⊢
  rcases List.append_eq_append_iff.mp e with ⟨w,r,_⟩|⟨w,r,_⟩
  · rw [r,List.append_assoc] at e g ⊢
    exact congrArg (a++·) (right t (List.append_cancel_left e) (List.append_cancel_left g) n)
  rw [r,List.append_assoc] at e g ⊢
  exact congrArg (c++·) (right t (List.append_cancel_left e.symm)
    (List.append_cancel_left g.symm) n).symm

theorem pair {x y : Register} (t : k<l)
    (e : Radix.input x k=Radix.input y k) (g : Radix.input x l=Radix.input y l) (n : Nat) :
    Radix.input x n=Radix.input y n := by
  simp only [Radix.input,State.mk.injEq] at e g ⊢
  exact ⟨e.1,extend t e.2 g.2 n⟩

/-- A finite union of predicates which each cover at most one
point or else cover everything can cover an infinite tail only
when one predicate covers everything. -/
theorem cover {α : Type} (p : α → Nat → Prop) (choices : List α)
    (close : ∀q∈choices,∀i j,i<j → p q i → p q j → ∀n,p q n)
    (fromIndex : Nat) (full : ∀n,fromIndex≤n → ∃q∈choices,p q n) :
    ∃q∈choices,∀n,p q n := by
  induction choices generalizing fromIndex with
  | nil =>
    obtain ⟨q,s,_⟩ := full _ (Nat.le_refl _)
    contradiction
  | cons q qs ih =>
    have skip (a : Nat) (f : ∀n,a≤n → ¬p q n) : ∃v∈q::qs,∀n,p v n := by
      obtain ⟨v,t,z⟩ := ih (fun i g => close i (List.mem_cons_of_mem _ g))
          (a+fromIndex) (fun n l => by
        obtain ⟨v,h,e⟩ := full n (by omega)
        rcases List.mem_cons.mp h with rfl|h
        · exact False.elim (f n (by omega) e)
        exact ⟨v,h,e⟩)
      exact ⟨v,List.mem_cons_of_mem _ t,z⟩
    by_cases found : ∃i,p q i
    · obtain ⟨i,e⟩ := found
      by_cases more : ∃j,i<j ∧ p q j
      · obtain ⟨j,t,g⟩ := more
        have h : q∈q::qs := List.mem_cons_self ..
        exact ⟨q,h,close q h i j t e g⟩
      exact skip (i+1) (fun j l g => more ⟨j,l,g⟩)
    exact skip 0 (fun i _ e => found ⟨i,e⟩)

abbrev Dates := Nat × Nat

def Match (x y : Register) (p : Dates) (n : Nat) :=
  turns (Radix.input x n) p.1=turns (Radix.input y n) p.2

def period (t : Nat) := 5^Branch.rank t

theorem lift (x : Register) (i t d : Nat) (h : i≤t) :
    ∃y : Register,∀n,turns (Radix.input x (d+period t*n)) i=Radix.input y n := by
  have l : Branch.rank i≤Branch.rank t := by unfold Branch.rank;omega
  obtain ⟨m,r⟩ := Nat.pow_dvd_pow 5 l
  obtain ⟨y,s⟩ := Radix.affine x i d
  refine ⟨Radix.regroup y m 0,fun n => ?_⟩
  rw [period,r,Nat.mul_assoc,s,←Radix.regroup.exact,Nat.zero_add]

/-- Any choice of the two times within the sweep budget either
always works on a residue, or works on at most one quotient. -/
theorem close {x y : Register} {p : Dates} {d t : Nat}
    (a : p.1≤t) (b : p.2≤t) (s : k<l)
    (e : Match x y p (d+period t*k)) (g : Match x y p (d+period t*l)) (n : Nat) :
    Match x y p (d+period t*n) := by
  obtain ⟨u,f⟩ := lift x p.1 t d a
  obtain ⟨v,r⟩ := lift y p.2 t d b
  simp only [Match,f,r] at e g ⊢
  exact pair s e g n

def Meets (x y : Register) (choices : List Dates) :=
  ∀n,∃p∈choices,Match x y p n

def Test (x y : Register) (choices : List Dates) (t : Nat) :=
  ∀d,d<period t → ∃p∈choices,Match x y p d ∧ Match x y p (d+period t)

/-- An exact finite test for a bounded meeting on every input. One
pair of sampling times must work on both samples in each residue.
Different residues may use completely different pairs. -/
theorem exact {x y : Register} {choices : List Dates} {t : Nat}
    (h : ∀p∈choices,p.1≤t ∧ p.2≤t) : Test x y choices t ↔ Meets x y choices := by
  constructor
  · intro f n
    have pos : 0<period t := Nat.pow_pos (by decide)
    obtain ⟨p,i,e,g⟩ := f _ (Nat.mod_lt n pos)
    have a := close (d:=n%period t) (h p i).1 (h p i).2 (Nat.zero_lt_one)
      (by simpa only [Nat.mul_zero,Nat.add_zero] using e)
      (by simpa only [Nat.mul_one] using g) (n/period t)
    rw [Nat.mod_add_div] at a
    exact ⟨p,i,a⟩
  intro f d _
  obtain ⟨p,i,m⟩ := cover (fun p n => Match x y p (d+period t*n)) choices
    (fun p i _ _ => close (h p i).1 (h p i).2) 0 (fun n _ => f _)
  exact ⟨p,i,by simpa only [Nat.mul_zero,Nat.add_zero] using m 0,
    by simpa only [Nat.mul_one] using m 1⟩

instance (x y : Register) (p : Dates) (n : Nat) : Decidable (Match x y p n) := by
  unfold Match
  infer_instance

def check (x y : Register) (choices : List Dates) (t : Nat) : Bool :=
  (List.range (period t)).all fun d =>
    choices.any fun p => decide (Match x y p d ∧ Match x y p (d+period t))

theorem checked {x y : Register} {choices : List Dates} {t : Nat}
    (h : ∀p∈choices,p.1≤t ∧ p.2≤t) : check x y choices t=true ↔ Meets x y choices := by
  rw [←exact h]
  simp only [check,Test,List.all_eq_true,List.mem_range,List.any_eq_true,decide_eq_true_eq]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.AffineTest
