import Rule30.ForwardCarryTransfer

/-!
Encoding a nonnegative count in one finite patch. A station is ready
exactly when every lower binary digit is zero. Its two relay writes
distinguish the zero and one cases of the next digit. Thus a sequence
of actual two-target writes finds the number of trailing zeros.
-/
namespace Rule30.ForwardCarry
open RingScan ForwardReach
open ForwardWall (Edge Through)

def count (y : Bool) (c : Nat) := rowAt (seed y) 0 c

def report (x : Tape) (g : Gate) :=
  (g.output (steps x g.write)).right ^^ (g.output (steps x g.use)).right

variable {y : Bool} {i j k c : Nat}

theorem count_finite (y : Bool) (c : Nat) :
    Edge (count y c) (37+2*(period 0*c)) := (program_edge y true).march _

theorem count_next (y : Bool) (c : Nat) :
    count y (c+1)=steps (count y c) (period 0) := advance _ _ _

theorem factor (i : Nat) : period 0*2^i=period i := by
  rw [period,period,←Nat.pow_add,show exponent 0+i=exponent i by unfold exponent;omega]

theorem aligned (y : Bool) (i k : Nat) :
    count y (2^i*k)=rowAt (seed y) i k := by
  rw [count,rowAt,rowAt,←Nat.mul_assoc,factor]

theorem phase_low (y : Bool) (i k : Nat) :
    count y (2^i*k) (station y i).site=decide (k%2=1) := by
  rw [aligned,odd]

theorem divisible_more (i k : Nat) : 2^(i+1) ∣ 2^i*k ↔ k%2=0 := by
  rw [Nat.pow_succ,←Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨n,e⟩
    rw [Nat.mul_assoc] at e
    exact ⟨n,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) e⟩
  exact Nat.mul_dvd_mul_left _

theorem ready_iff (y : Bool) (i c : Nat) :
    Launch (count y c) (station y i) y true ↔ 2^i∣c := by
  induction i with
  | zero =>
    exact ⟨fun _ => Nat.one_dvd _,fun _ => launch y 0 c⟩
  | succ i ih =>
    constructor
    · intro h
      have b := increases y i
      have a : Launch (count y c) (station y i) y true :=
        ⟨by have := (location y i).2.1;omega,h.header.short (by unfold Gate.site at b;omega)⟩
      obtain ⟨k,rfl⟩ := ih.mp a
      rw [divisible_more]
      have q := h.header _ b
      have := (location y i).2.1
      rw [phase_low,(program_edge y true).after _ (by unfold Gate.site;omega)] at q
      by_cases u : k%2=1
      · simp [u] at q
      omega
    rintro ⟨k,rfl⟩
    rw [aligned]
    exact launch _ _ _

theorem report_at (y : Bool) (i k : Nat) :
    report (count y (2^i*k)) (station y i)=decide (k%2=1) := by
  obtain ⟨a,b,_,_,_,v⟩ := operation y i k
  rw [report,aligned,Gate.output,Gate.output,v,b,a]
  exact (show ∀ (p : Pair) (q : Bool),(p.right ^^ (p.toggle (!q)).right)=q by
    intro p q;cases q <;> simp [Pair.toggle]) _ _

theorem report_iff (h : 2^i∣c) :
    report (count y c) (station y i)=false ↔ 2^(i+1)∣c := by
  obtain ⟨k,rfl⟩ := h
  rw [report_at,divisible_more]
  simp only [decide_eq_false_iff_not]
  omega

theorem silent (y : Bool) (i c : Nat) :
    (∀ j<i,report (count y c) (station y j)=false) ↔ 2^i∣c := by
  induction i with
  | zero => simp
  | succ i ih =>
    constructor
    · intro h
      have d := ih.mp (fun j b => h j (by omega))
      exact (report_iff d).mp (h i (by omega))
    intro h
    have d : 2^i∣c := by
      rw [Nat.pow_succ] at h
      exact Nat.dvd_trans (Nat.dvd_mul_right _ 2) h
    intro j b
    by_cases e : j=i
    · subst j;exact (report_iff d).mpr h
    exact ih.mpr d j (by omega)

theorem first_report (y : Bool) (i c : Nat) :
    ((∀ j<i,report (count y c) (station y j)=false) ∧
      report (count y c) (station y i)=true) ↔ (2^i∣c ∧ ¬2^(i+1)∣c) := by
  rw [silent]
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,fun e => (Ne.symm Bool.false_ne_true) (h.symm.trans ((report_iff d).mpr e))⟩
  rintro ⟨d,h⟩
  exact ⟨d,(show ∀ v : Bool,v≠false → v=true by decide) _ (fun e => h ((report_iff d).mp e))⟩

theorem finite_report (y : Bool) (c : Nat) :
    (∃ i,report (count y c) (station y i)=true) ↔ 0<c := by
  constructor
  · rintro ⟨i,h⟩
    by_cases z : c=0
    · subst c
      have e := (silent y (i+1) 0).mpr (Nat.dvd_zero _) i (by omega)
      exact False.elim ((Ne.symm Bool.false_ne_true) (h.symm.trans e))
    omega
  intro b
  apply Classical.byContradiction
  intro no
  have d := (silent y c c).mp (fun j _ =>
    Bool.eq_false_iff.mpr (fun u => no ⟨j,u⟩))
  have s := Nat.le_of_dvd b d
  have := Nat.lt_two_pow_self (n:=c)
  omega

end Rule30.ForwardCarry
