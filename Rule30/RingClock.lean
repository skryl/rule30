import Rule30.RingTail

/-!
Follow the inverse orbit of a single one. The first two scans give
all ones and then 100 repeated. At every later pass a circular word
is kept, either at its old length or with its least period doubled.
No two passes ever have equal tails.
-/
namespace Rule30.RingScan

def spike : Tape := fun i => decide (i=0)
def dark : Tape := fun _ => false
def white : Tape := fun _ => true
def third : Tape := fun i => decide (i%3=0)

theorem first : scan spike=white := by
  have h : push white=spike := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | i+2 => simp [push,white,spike]
  exact unique _ _ ((invert _).trans h.symm)

theorem second : scan white=third := by
  have h : push third=white := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | i+2 =>
      simp only [push,third,white]
      rcases (show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega) with h|h|h
      all_goals rw [show (i+2)%3=(i%3+2)%3 by omega,
        show (i+1)%3=(i%3+1)%3 by omega,h]
      all_goals decide
  exact unique _ _ ((invert _).trans h.symm)

theorem dark_fixed (n : Nat) : steps dark n=dark := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps,ih]
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | i+2 => rfl

theorem dim : Equal spike dark := by
  refine ⟨1,?_⟩
  intro i hi
  simp [spike,dark,show i≠0 by omega]


/-- Activation is defined by its two actual tails. -/
structure Source where
  body : Tape
  cut : Nat
  quiet : ∀ i≥cut,body i=false
  live : ∀ i≥cut,scan body i=true

def single : Source where
  body := spike
  cut := 1
  quiet := by intro i hi;simp [spike,show i≠0 by omega]
  live := by intro i _;rw [first];rfl

variable (s : Source)

theorem persistent (n : Nat) : ¬Equal (passes s.body (n+1)) dark := by
  intro e
  have a := e.steps n
  rw [Nat.add_comm n 1,passes_add,cancel,dark_fixed] at a
  obtain ⟨b,h⟩ := a
  have z := h (s.cut+b) (by omega)
  change scan s.body _=false at z
  rw [s.live _ (by omega)] at z
  contradiction

theorem distinct (m n : Nat) (lt : m<n) :
    ¬Equal (passes s.body m) (passes s.body n) := by
  intro e
  have a := e.steps m
  rw [cancel,show n=(n-m-1+1)+m by omega,passes_add,cancel] at a
  exact persistent s _ (a.symm.trans ⟨_,s.quiet⟩)

def Source.tape (n : Nat) := passes s.body (2+n)
def Source.edge (n : Nat) := (s.cut+3)*3^n

theorem start : single.tape 0=third := by
  change scan (scan spike)=third
  rw [first,second]

theorem issue (n : Nat) : s.tape (n+1)=scan (s.tape n) := rfl

theorem mixed (n : Nat) : ¬Equal (s.tape n) white := by
  intro e
  exact distinct s 1 (2+n) (by omega) ((show Equal (scan s.body) white from
    ⟨_,s.live⟩).trans e.symm)

theorem edge_step (n : Nat) : s.edge (n+1)=s.edge n*3 := by
  rw [Source.edge,Source.edge,Nat.pow_succ,Nat.mul_assoc]

theorem sufficient (n : Nat) : 2+n≤s.edge n := by
  induction n with
  | zero => simp [Source.edge]
  | succ n ih => rw [edge_step];omega

open Classical in
noncomputable def Source.size : Nat → Nat
  | 0 => 3
  | n+1 => if Eventual (s.tape (n+1)) (size n) then size n else 2*size n

theorem initial : Least (s.tape 0) 3 ∧ Repeats (s.tape 0) s.cut 3 := by
  let x := scan s.body
  change Least (scan x) 3 ∧ Repeats (scan x) _ _
  have z (i : Nat) (hi : s.cut≤i) :
      state x (i+3)=state x i ∧
      (scan x i≠scan x (i+1) ∨ scan x i≠scan x (i+2)) := by
    have e (j : Nat) (hj : s.cut≤j) : x j=true := s.live j hj
    unfold scan
    rw [state,state,state,e (i+2) (by omega),e (i+1) (by omega),e i hi]
    cases state x i <;> decide
  have a : Repeats x s.cut 3 := fun i hi =>
    (s.live (i+3) (by omega)).trans (s.live i hi).symm
  have h := a.lock (Nat.le_refl _) (z _ (Nat.le_refl _)).1
  refine ⟨⟨by decide,⟨_,h⟩,?_⟩,h⟩
  intro p hp e
  have c := h.promote (by decide) e
  have d := c s.cut (by omega)
  rcases (show p=1 ∨ p=2 ∨ 3≤p by omega) with t|t|t
  · subst p
    have b := c (s.cut+1) (by omega)
    exact False.elim ((z _ (Nat.le_refl _)).2.elim (fun ne => ne d.symm)
      (fun ne => ne (b.trans d).symm))
  · subst p
    have b := c (s.cut+1) (by omega)
    rw [show s.cut+1+2=s.cut+3 by omega,h _ (by omega)] at b
    exact False.elim ((z _ (Nat.le_refl _)).2.elim (fun ne => ne b)
      (fun ne => ne d.symm))
  exact t

structure Source.Ring (n : Nat) : Prop where
  least : Least (s.tape n) (s.size n)
  small : s.size n≤s.edge n
  stable : Repeats (s.tape n) (s.edge n) (s.size n)

theorem ring (n : Nat) : s.Ring n := by
  classical
  induction n with
  | zero => exact ⟨(initial s).1,by simp [Source.size,Source.edge],(initial s).2.later (by simp [Source.edge])⟩
  | succ n ih =>
    have a := ih.stable.double ih.least.1 (mixed s n)
    have b := ih.small
    have c : s.edge n+2*s.size n≤s.edge (n+1) := by rw [edge_step];omega
    have d := ih.least.1
    suffices h : Least (s.tape (n+1)) (s.size (n+1)) ∧ s.size (n+1)≤s.edge (n+1) ∧
        Repeats (s.tape (n+1)) (s.edge (n+1)) (s.size (n+1)) from ⟨h.1,h.2.1,h.2.2⟩
    rw [Source.size]
    split
    · rename_i h
      exact ⟨ih.least.next h,by omega,(a.promote (by omega) h).later c⟩
    · rename_i h
      exact ⟨ih.least.double h ⟨_,a⟩,by omega,a.later c⟩

def Source.Doubles (n : Nat) := s.size (n+1)=2*s.size n

theorem change (n : Nat) : s.size (n+1)=s.size n ∨ s.Doubles n := by
  unfold Source.Doubles
  rw [Source.size]
  split <;> simp

variable {s : Source}

theorem excludes {n : Nat} (d : s.Doubles n) : ¬Eventual (s.tape (n+1)) (s.size n) := by
  intro e
  have p := (ring s n).least.1
  have h := (ring s (n+1)).least.2.2 _ p e
  unfold Source.Doubles at d
  omega

end Rule30.RingScan
