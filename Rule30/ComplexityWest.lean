import Rule30.BlankCodeDeadline

/-!
Conditional writes on the front travelling west. Coordinates in this
file are ordinary sites at tick zero. At tick t, column j is at j - t.
After settling, shifting the phase by h toggles one bit. The next
doubling supplies an independent second bit, with a controlled update
every h ticks.
-/
namespace Rule30.Complexity.West
open BlankCode

set_option Elab.async false

variable {x : Row} {b i j : Int} {h k t u : Nat}

def Earlier (x : Row) (h : Nat) (i : Int) := ∃t, Switch x h t i

theorem earlier (a : Center.Edge x b) (p : 0<h) :
    ∃i, b≤i ∧ i<b+↑(limit h) ∧ Earlier x h i := by
  obtain ⟨i,t,l,r,s,_⟩ := switch p a
  exact ⟨i,l,r,t,s⟩

theorem unique (s : Earlier x h i) (r : Earlier x h j) : i=j := by
  obtain ⟨t,s⟩ := s
  obtain ⟨v,r⟩ := r
  have a : ¬i<j := fun w => s.changes (t+v) (by omega) (r.past _ (by omega) i w)
  have c : ¬j<i := fun w => r.changes (t+v) (by omega) (s.past _ (by omega) j w)
  omega

theorem order (s : Earlier x h i) (r : Earlier x (h*2) j) : i+3≤j := by
  obtain ⟨t,s⟩ := s
  obtain ⟨v,r⟩ := r
  obtain ⟨w,l,g⟩ := s.high
  let d := w+v
  have m : t≤d := by unfold d;omega
  have n : v≤d := by unfold d;omega
  have ij : i<j := by
    by_cases a : j<i
    · exact False.elim (r.changes d n (s.earlier m 2 j a))
    by_cases b : j=i
    · subst j
      exact False.elim (r.changes d n (s.double m).symm)
    omega
  have c : j≠i+1 := by
    intro e
    have f := r.low n
    have z := r.low (u:=d+h) (by omega)
    rw [e,Int.add_sub_cancel] at z f
    exact s.changes d m (f.trans z.symm)
  have a : j≠i+2 := by
    intro e
    have f := r.low n
    rw [show j-1=i+1 by omega,g d (by unfold d;omega)] at f
    contradiction
  omega

def state (x : Row) (i j : Int) (t : Nat) := (rim x t i,rim x t j)

def action (c : Bool) (s : Bool × Bool) : Bool × Bool :=
  (!s.1,s.2 ^^ (s.1 ^^ c))

theorem four (c a b : Bool) :
    let s := (a,b)
    let f := action c
    f (f s)= (a,!b) ∧ f (f (f (f s)))=s ∧
    ∀u v : Bool, (u,v)=s ∨ (u,v)=f s ∨ (u,v)=f (f s) ∨ (u,v)=f (f (f s)) := by
  revert c a b
  decide

def write (x : Row) (h : Nat) (i j : Int) (t : Nat) :=
  (rim x t j ^^ rim x (t+h) j) ^^ rim x t i

theorem stable (s : Switch x h t i) (r : Switch x (h*2) t j) (l : t≤u) :
    write x h i j (u+h)=write x h i j u := by
  rw [write,write,show u+h+h=u+h*2 by omega,r.flip l,s.flip l]
  generalize rim x u i=a
  generalize rim x u j=b
  generalize rim x (u+h) j=c
  cases a <;> cases b <;> cases c <;> rfl

theorem step (s : Switch x h t i) (l : t≤u) :
    state x i j (u+h)=action (write x h i j u) (state x i j u) := by
  simp only [state,action,write,s.flip l]
  generalize rim x u i=a
  generalize rim x u j=b
  generalize rim x (u+h) j=c
  cases a <;> cases b <;> cases c <;> rfl

theorem gate (s : Switch x h t i) (r : Switch x (h*2) t j) (l : t≤u) :
    ∃c : Bool, ∀n : Nat,
      state x i j (u+h*(n+1))=action c (state x i j (u+h*n)) := by
  have a (n : Nat) : write x h i j (u+h*n)=write x h i j u := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,stable s r (by omega),ih]
  refine ⟨write x h i j u,fun n => ?_⟩
  rw [Nat.mul_succ,←Nat.add_assoc,step s (by omega),a]

theorem ready (p : Earlier x h i) (q : Earlier x k j) :
    ∃t, Switch x h t i ∧ Switch x k t j := by
  obtain ⟨u,p⟩ := p
  obtain ⟨v,q⟩ := q
  exact ⟨u+v,⟨fun _ l => p.past _ (by omega),fun _ l => p.changes _ (by omega)⟩,
    ⟨fun _ l => q.past _ (by omega),fun _ l => q.changes _ (by omega)⟩⟩

theorem levels (a : Center.Edge x b) (p : 0<h) :
    ∃r : Nat → Int,
      (∀n, b≤r n ∧ r n<b+↑(limit (h*2^n)) ∧ Earlier x (h*2^n) (r n)) ∧
      ∀n, r n+3≤r (n+1) ∧ ∃t, ∀u≥t, ∃c, ∀d,
        state x (r n) (r (n+1)) (u+h*2^n*(d+1))=
        action c (state x (r n) (r (n+1)) (u+h*2^n*d)) := by
  have H (n : Nat) := earlier a (Nat.mul_pos p (Nat.two_pow_pos n))
  let r := fun n => Classical.choose (H n)
  have R (n : Nat) : Earlier x (h*2^n) (r n) := (Classical.choose_spec (H n)).2.2
  refine ⟨r,fun n => Classical.choose_spec (H n),fun n => ?_⟩
  have e := R (n+1)
  rw [Nat.pow_succ,←Nat.mul_assoc] at e
  obtain ⟨t,s,z⟩ := ready (R n) e
  exact ⟨order (R n) e,t,fun _ l => gate s z l⟩

end Rule30.Complexity.West
