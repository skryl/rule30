import Rule30.RingScan

/-!
Spatial periods on an eventual left tail. The old period divides
any new period because the forward local rule recovers the old tape.
An inverse scan can at most double the period as soon as the word
contains a zero.
-/
namespace Rule30.RingScan
open Carry

def Equal (x y : Tape) := ∃ b, ∀ i≥b,x i=y i
def Repeats (x : Tape) (b p : Nat) := ∀ i≥b,x (i+p)=x i
def Eventual (x : Tape) (p : Nat) := ∃ b,Repeats x b p
def Least (x : Tape) (p : Nat) :=
  0<p ∧ Eventual x p ∧ ∀ q,0<q → Eventual x q → p≤q

variable {x y z : Tape} {b c i j p q : Nat}

theorem Equal.symm (e : Equal x y) : Equal y x := by
  obtain ⟨a,h⟩ := e
  exact ⟨a,fun k hk => (h k hk).symm⟩

theorem Equal.trans (e : Equal x y) (f : Equal y z) : Equal x z := by
  obtain ⟨a,h⟩ := e
  obtain ⟨d,g⟩ := f
  exact ⟨a+d,fun k hk => (h k (by omega)).trans (g k (by omega))⟩

theorem Equal.push (e : Equal x y) : Equal (RingScan.push x) (RingScan.push y) := by
  obtain ⟨a,h⟩ := e
  refine ⟨a+2,?_⟩
  rintro (_|_|k) hk
  · omega
  · omega
  rw [RingScan.push,RingScan.push,h _ (by omega),h _ (by omega),h _ (by omega)]

theorem Equal.steps (e : Equal x y) (n : Nat) :
    Equal (RingScan.steps x n) (RingScan.steps y n) := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih.push

theorem Repeats.later (h : Repeats x b p) (le : b≤c) : Repeats x c p :=
  fun k hk => h k (by omega)

theorem Repeats.multiple (h : Repeats x b p) (n : Nat) : Repeats x b (p*n) := by
  induction n with
  | zero => simp [Repeats]
  | succ n ih =>
    intro k hk
    rw [Nat.mul_succ,← Nat.add_assoc,h _ (by omega),ih _ hk]

theorem Repeats.promote (h : Repeats x b p) (hp : 0<p) (e : Eventual x q) :
    Repeats x b q := by
  obtain ⟨a,f⟩ := e
  have ge : a≤p*a := Nat.le_mul_of_pos_left a hp
  intro k hk
  rw [← h.multiple a (k+q) (by omega),show k+q+p*a=k+p*a+q by omega,
    f _ (by omega),h.multiple a k hk]

theorem Repeats.push (h : Repeats x b p) : Repeats (RingScan.push x) (b+2) p := by
  rintro (_|_|k) hk
  · omega
  · omega
  rw [show k+2+p=k+p+2 by omega,RingScan.push,RingScan.push,
    show k+p+2=k+2+p by omega,show k+p+1=k+1+p by omega,
    h _ (by omega),h _ (by omega),h _ (by omega)]

theorem Eventual.push (h : Eventual x p) : Eventual (RingScan.push x) p := by
  obtain ⟨a,g⟩ := h
  exact ⟨_,g.push⟩

theorem Eventual.previous (h : Eventual (scan x) p) : Eventual x p := by
  have e := h.push
  rwa [invert] at e

theorem Eventual.sub (h : Eventual x p) (g : Eventual x q) (le : p≤q) :
    Eventual x (q-p) := by
  obtain ⟨a,f⟩ := h
  obtain ⟨d,t⟩ := g
  refine ⟨a+d,?_⟩
  intro k hk
  rw [← f (k+(q-p)) (by omega),show k+(q-p)+p=k+q by omega,t _ (by omega)]

theorem Least.next (h : Least x p) (e : Eventual (scan x) p) : Least (scan x) p :=
  ⟨h.1,e,fun _ hk g => h.2.2 _ hk g.previous⟩

theorem Least.double (h : Least x p) (e : ¬Eventual (scan x) p)
    (r : Eventual (scan x) (2*p)) : Least (scan x) (2*p) := by
  refine ⟨by have := h.1;omega,r,?_⟩
  intro k hk g
  have a := h.2.2 _ hk g.previous
  have ne : p≠k := fun eq => e (eq.symm ▸ g)
  have d := h.2.2 (k-p) (by omega) (h.2.1.sub g.previous a)
  omega

theorem Repeats.lock (h : Repeats x b p) (le : b≤i) (key : state x (i+p)=state x i) :
    Repeats (scan x) i p := by
  have f (n : Nat) : state x (i+n+p)=state x (i+n) := by
    induction n with
    | zero => exact key
    | succ n ih =>
      rw [show i+(n+1)+p=i+n+p+1 by omega,show i+(n+1)=i+n+1 by omega,
        state,state,ih,h _ (by omega)]
  intro k hk
  rw [scan,scan,show k+p+1=i+(k+1-i)+p by omega,f,show i+(k+1-i)=k+1 by omega]

theorem Repeats.zero (h : Repeats x b p) (hp : 0<p)
    (nz : ¬Equal x (fun _ => true)) :
    ∃ i,b≤i ∧ i<b+p ∧ x i=false := by
  by_cases z : ∃ i,b≤i ∧ i<b+p ∧ x i=false
  · exact z
  apply False.elim
  apply nz
  refine ⟨b,?_⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases lt : k<b+p
    · cases e : x k
      · exact False.elim (z ⟨k,hk,lt,e⟩)
      rfl
    rw [← show k-p+p=k by omega,h _ (by omega)]
    exact ih _ (by omega) (by omega)

theorem Repeats.double (h : Repeats x b p) (hp : 0<p)
    (nz : ¬Equal x (fun _ => true)) :
    Repeats (scan x) (b+2*p) (2*p) := by
  obtain ⟨k,hk,lt,zero⟩ := h.zero hp nz
  have pair : state x (k+1+p)=state x (k+1) ∨
      state x (k+1+p+p)=state x (k+1+p) ∨ state x (k+1+p+p)=state x (k+1) := by
    rw [show k+1+p+p=k+p+p+1 by omega,show k+1+p=k+p+1 by omega,
      state,state,state,h (k+p) (by omega),h k hk,zero]
    cases state x (k+p+p) <;> cases state x (k+p) <;> cases state x k <;> decide
  rw [Nat.mul_comm 2 p]
  rcases pair with e|e|e
  · exact ((h.lock (by omega) e).multiple 2).later (by omega)
  · exact ((h.lock (by omega) e).multiple 2).later (by omega)
  apply ((h.multiple 2).lock (i:=k+1) (by omega) ?_).later (by omega)
  rwa [show k+1+p*2=k+1+p+p by omega]

end Rule30.RingScan
