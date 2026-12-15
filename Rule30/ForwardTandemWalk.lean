import Rule30.Ruler

/-!
Two time cursors on the same film. The lead reads each successive
strobe. The follower holds or advances by one strobe. A 28-state
phase gives both a modulo-seven report and the two possible
transfer rates. No transition tests the time or the gap length.
-/
namespace Rule30.ForwardTandem

abbrev Film := Nat → Row
abbrev Rate := Option Bool

structure Place where
  lead : Nat
  follow : Nat
  phase : Fin 28

def degree : Rate → Nat
  | none => 0
  | some b => if b then 3 else 2

def advance (r : Rate) (a : Place) : Place :=
  ⟨a.lead+1,a.follow+if a.phase.val%4<degree r then 1 else 0,
    ⟨(a.phase.val+1)%28,Nat.mod_lt _ (by decide)⟩⟩

def walk (r : Rate) (a : Place) : Nat → Place
  | 0 => a
  | k+1 => advance r (walk r a k)

theorem speed (r : Rate) (a : Place) :
    (advance r a).lead=a.lead+1 ∧
      ((advance r a).follow=a.follow ∨ (advance r a).follow=a.follow+1) := by
  unfold advance
  split <;> simp

theorem motion (r : Rate) (a : Place) (n : Nat) :
    (walk r a n).lead=a.lead+n ∧
    (walk r a n).phase.val=(a.phase.val+n)%28 := by
  induction n with
  | zero => simp [walk,Nat.mod_eq_of_lt a.phase.isLt]
  | succ n ih =>
    simp only [walk,advance,ih.1,ih.2,Nat.mod_add_mod,Nat.add_assoc,true_and]

theorem join (r : Rate) (a : Place) (m n : Nat) :
    walk r a (m+n)=walk r (walk r a m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,walk,walk,ih]

theorem resting (a : Place) (n : Nat) :
    (walk none a n).follow=a.follow := by
  induction n <;> simp_all [walk,advance,degree]

theorem four (r : Rate) (a : Place) :
    (walk r a 4).follow=a.follow+degree r := by
  simp only [walk,advance]
  rcases r with _|(_|_) <;> simp only [degree,Bool.false_eq_true,if_true,if_false] <;>
    split <;> split <;> split <;> split <;> omega

theorem transfer (r : Rate) (a : Place) (m : Nat) :
    (walk r a (4*m)).follow=a.follow+m*degree r := by
  induction m with
  | zero => simp [walk]
  | succ m ih => rw [Nat.mul_succ,join,four,ih,Nat.succ_mul,Nat.add_assoc]

def blank (x : Row) (r : Int) :=
  (List.range (-2-r).toNat).all fun i => !(x (r+↑i))

theorem clear (x : Row) (r : Int) :
    blank x r=true ↔ ∀ i, r≤i → i< -2 → x i=false := by
  simp only [blank,List.all_eq_true,List.mem_range,Bool.not_eq_true']
  constructor
  · intro h i l u
    have z := h (i-r).toNat (by omega)
    rw [show r+↑(i-r).toNat=i by omega] at z
    exact z
  exact fun h i p => h _ (by omega) (by omega)

/-- The anchor is held during this walk. Only the new row is tested. -/
inductive Chase (L : Film) (a : Int) (r : Rate) : Place → Place → Prop
  | stop {p} : blank (L (p.lead+1)) a=true → Chase L a r p (advance r p)
  | step {p q} : blank (L (p.lead+1)) a=false →
      Chase L a r (advance r p) q → Chase L a r p q

variable {L : Film} {a : Int} {r : Rate} {p q q' : Place}

theorem Chase.unique (h : Chase L a r p q) (g : Chase L a r p q') : q=q' := by
  induction h generalizing q' with
  | stop u => cases g <;> simp_all
  | step u _ ih =>
    cases g with
    | stop z => rw [z] at u;contradiction
    | step _ z => exact ih z

theorem Chase.later (h : Chase L a r p q) :
    p.lead<q.lead ∧ p.follow≤q.follow ∧ q.follow-p.follow≤q.lead-p.lead ∧
      blank (L q.lead) a=true := by
  induction h with
  | @stop s u =>
    have z := speed r s
    rw [z.1]
    exact ⟨by omega,by omega,by omega,u⟩
  | @step s t _ _ ih =>
    have z := speed r s
    exact ⟨by omega,by omega,by omega,ih.2.2.2⟩

theorem chase {n : Nat} (r : Rate) (u : 0<n)
    (h : blank (L (p.lead+n)) a=true)
    (early : ∀ m, 0<m → m<n → blank (L (p.lead+m)) a=false) :
    Chase L a r p (walk r p n) := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n
      exact .stop h
    rw [Nat.add_comm n 1,join,show walk r p 1=advance r p from rfl]
    apply Chase.step (early 1 (by omega) (by omega))
    apply ih (by omega)
    · rwa [(speed r p).1,show p.lead+1+n=p.lead+(n+1) by omega]
    intro m lo hi
    rw [(speed r p).1,Nat.add_assoc]
    exact early _ (by omega) (by omega)

end Rule30.ForwardTandem
