import Rule30.PentaTollSwiftPipe

/-! A necessary test for every instance of this timing law.
Vacant slot zero has a complete nine-ary tree of vacant descendants.
The required silence is much stronger than long average delays. -/
namespace Rule30.Penta.Toll.Swift.Nine.Code
set_option Elab.async false
variable {α : Type} {c : Code α} {w : List α} {u v : Nat → Bool}

/-- Start of the d-th generation for a prefix of length N. -/
def first (N : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => N + 9*first N d

theorem after {N : Nat} (l : 0<N) (d : Nat) : d≤first N d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih => rw [first];omega

theorem Pipe.early (p : c.Pipe w u v) (ne : w≠[]) (j : Nat) (l : j<20) :
    u j=false := by
  have h : 0<w.length := List.length_pos_iff.mpr ne
  have r := (c.rootRange w[0]).2
  have b : 20≤c.root w[0] := by unfold root;omega
  have a := p.initial 0 h j (by omega)
  rw [Nat.mul_zero,Nat.zero_add] at a
  exact Bool.eq_false_iff.mpr (fun g => by have := a.mp g;omega)

theorem Pipe.gap (p : c.Pipe w u v) (ne : w≠[]) (act : ∀k,v k=true → u (k/3)=true)
    (d i : Nat) (l : i<20*9^d) : u (first (c.period*w.length) d+i)=false := by
  induction d generalizing i with
  | zero => rw [first,Nat.zero_add];exact p.early ne i l
  | succ d ih =>
    rw [Nat.pow_succ] at l
    let j := first (c.period*w.length) d
    have a := p.copy (3*j+i/3) (i%3) (by omega)
    rw [first,show c.period*w.length+9*j+i=c.period*w.length+3*(3*j+i/3)+i%3 by omega]
    apply Bool.eq_false_iff.mpr
    intro g
    have h := act _ (a.mp g).2
    rw [show (3*j+i/3)/3=j+i/9 by omega,ih (i/9) (by omega)] at h
    contradiction

theorem Pipe.gaps (p : c.Pipe w u v) (ne : w≠[]) (act : ∀k,v k=true → u (k/3)=true)
    (t d : Nat) : ∃j,t≤j ∧ (∀i,i<d → u (j+i)=false) ∧ (∀i,i<3*d → v (3*j+i)=false) := by
  let j := first (c.period*w.length) (t+d)
  have a := after (Nat.mul_pos c.pos (List.length_pos_iff.mpr ne)) (t+d)
  have b : d<20*9^(t+d) := by
    have := Nat.lt_two_pow_self (n:=t+d)
    have := Nat.pow_le_pow_left (show 2≤9 by decide) (t+d)
    omega
  have h (i : Nat) (l : i<d) : u (j+i)=false := p.gap ne act _ i (by omega)
  refine ⟨j,by unfold j;omega,h,?_⟩
  intro i l
  apply Bool.eq_false_iff.mpr
  intro g
  have z := act _ g
  rw [show (3*j+i)/3=j+i/3 by omega,h _ (by omega)] at z
  contradiction

theorem mismatch {a : Nat → Bool} (live : ∀k,∃i,k≤i ∧ a i=true)
    (gaps : ∀t p,∃j,t≤j ∧ ∀i,i<p → a (j+i)=false)
    (t p : Nat) (l : 0<p) : ∃i,t≤i ∧ a (i+p)≠a i := by
  obtain ⟨j,r,s⟩ := gaps t p
  obtain ⟨k,b,f⟩ := live j
  apply Classical.byContradiction
  intro h
  have silent (n : Nat) : a (j+n)=false := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases e : n<p
      · exact s n e
      have z := ih (n-p) (by omega)
      by_cases u : a (j+(n-p)+p)=a (j+(n-p))
      · rw [show j+n=j+(n-p)+p by omega,u,z]
      exact False.elim (h ⟨_,by omega,u⟩)
  have g := silent (k-j)
  rw [Nat.add_sub_of_le b,f] at g
  contradiction

end Rule30.Penta.Toll.Swift.Nine.Code
