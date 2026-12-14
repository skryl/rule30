import Rule30.QuickLibrarySealEdit

/-!
The next scale can reuse the same physical bit as its address. The
three return laws distinguish whether that bit lies at the first,
second or neither record. An adjacent transfer has one fixed offset
for all the writes in question. Only the first two laws give this link.
-/
namespace Rule30.Quick.Seven.Library.Seal
open Braid

variable {x : Row} {r v : Int} {n t u : Nat} {s q : Keys}

def loadTime (n t : Nat) (s : Keys) (m : Nat) := start n t m+(times s).load

theorem Station.run (g : Station x r n t s) : Acts x r n t s true := g.active (fun _ _ => rfl)

theorem Station.lower (g : Station x r n t s) (k : Station x v (n+1) u q) : v<r := by
  have eq := k.front.inverts 0
  rw [Nat.add_zero,moving_zero,double] at eq
  by_cases e : v=r
  · subst v
    rw [Nat.two_mul,g.front.inverts] at eq
    have f := g.front.inverts 0
    rw [Nat.add_zero,moving_zero] at f
    rw [f] at eq
    simp at eq
  apply Int.lt_of_not_ge
  intro le
  have a := g.front.returns 0 2 v (by omega)
  rw [Nat.add_zero,moving_zero] at a
  rw [a] at eq
  simp at eq

private theorem twice (p : Mode) (b : Bits) :
    (p.commit (p.commit b)).2.1=(b.2.1 ^^ decide (p=.first)) ∧
    (p.commit (p.commit b)).2.2=(b.2.2 ^^ decide (p≠.both)) := by
  rcases b with ⟨a,c,d⟩; cases p <;> decide +revert

theorem Station.position (g : Station x r n t s) (k : Station x v (n+1) u q) :
    (mode s=.first ∧ v=r-1) ∨ (mode s=.second ∧ v=r-2) ∨ (mode s=.both ∧ v<r-2) := by
  have e : load x r n t s 2=(mode s).commit ((mode s).commit (load x r n t s 0)) := by
    rw [show 2=0+1+1 by rfl,g.run.reload,g.run.reload,if_pos rfl,if_pos rfl]
  have a := twice (mode s) (load x r n t s 0)
  rw [←e] at a
  let b := t+(times s).load
  have high := k.front.later b
  have hit := k.front.inverts b
  have le := g.lower k
  simp only [load,atTick,start,read,Nat.zero_mul,Nat.zero_add,←double,Nat.add_assoc] at a
  change moving x (periodAt (n+1)+b) (r-1)=(moving x b (r-1) ^^ decide (mode s=.first)) ∧
    moving x (periodAt (n+1)+b) (r-2)=(moving x b (r-2) ^^ decide (mode s≠.both)) at a
  cases c : mode s with
  | first =>
    left
    refine ⟨rfl,?_⟩
    have h : moving x (periodAt (n+1)+b) (r-1)≠moving x b (r-1) := by simp [a.1,c]
    exact Int.le_antisymm (by omega) (Int.le_of_not_gt (fun lt => h (high.2 _ lt).symm))
  | second =>
    right;left
    refine ⟨rfl,?_⟩
    have m : v≠r-1 := by intro eq;rw [eq,a.1] at hit; simp [c] at hit
    have h : moving x (periodAt (n+1)+b) (r-2)≠moving x b (r-2) := by simp [a.2,c]
    exact Int.le_antisymm (by omega) (Int.le_of_not_gt (fun lt => h (high.2 _ lt).symm))
  | both =>
    right;right
    have m : v≠r-1 := by intro eq;rw [eq,a.1] at hit; simp [c] at hit
    have z : v≠r-2 := by intro eq;rw [eq,a.2] at hit; simp [c] at hit
    exact ⟨rfl,by omega⟩

private theorem marked (g : Station x r n t s) (a : Bool) :
    ∃ d<2, ∀ j, address x r n t s (2*j+d)=a := by
  have alt (j : Nat) := (g.run.reuse j).1
  have first : ∃ d<2, address x r n t s d=a := by
    by_cases h : address x r n t s 0=a
    · exact ⟨0,by decide,h⟩
    refine ⟨1,by decide,?_⟩
    rw [show 1=0+1 by rfl,alt]
    cases e : address x r n t s 0 <;> cases a <;> simp [e] at h ⊢
  obtain ⟨d,lt,h⟩ := first
  refine ⟨d,lt,?_⟩
  intro j
  induction j with
  | zero => simpa using h
  | succ j ih => rw [show 2*(j+1)+d=2*j+d+1+1 by omega,alt,alt,Bool.not_not,ih]

structure Transfer (x : Row) (r v : Int) (n t u : Nat) (s q : Keys)
    (a : Bool) (d f : Nat) : Prop where
  exact : v=target r a
  source : d<2
  destination : 1≤f ∧ f≤2
  selected : ∀ j, address x r n t s (2*j+d)=a
  later : ∀ j, writeTime n t s (2*j+d)<loadTime (n+1) u q (j+f)
  readout : ∀ j, address x v (n+1) u q (j+f)=result x r n t s (2*j+d)

theorem Station.route (g : Station x r n t s) (k : Station x v (n+1) u q)
    (a : Bool) (eq : v=target r a) : ∃ d f, Transfer x r v n t u s q a d f := by
  obtain ⟨d,ld,marks⟩ := marked g a
  have raw (j : Nat) : result x r n t s (2*j+d)=moving x (writeTime n t s (2*j+d)) v := by
    rw [result,marks,eq,chosen (moving x (writeTime n t s (2*j+d))) r a]
    rfl
  have alt (i : Nat) := (k.run.reuse i).1
  have reach : ∃ f, (1≤f ∧ f≤2) ∧ address x v (n+1) u q f=result x r n t s d := by
    by_cases h : address x v (n+1) u q 1=result x r n t s d
    · exact ⟨1,by decide,h⟩
    refine ⟨2,by decide,?_⟩
    rw [show 2=1+1 by rfl,alt]
    cases a : address x v (n+1) u q 1 <;> cases b : result x r n t s d <;> simp [a,b] at h ⊢
  obtain ⟨f,bnd,hit⟩ := reach
  refine ⟨d,f,eq,ld,bnd,marks,?_,?_⟩
  · intro j
    have early := g.early
    have size := order s
    have hi : 2^3≤2^n := Nat.pow_le_pow_right (by decide) g.deep
    have gap : 402<periodAt n := by unfold periodAt; omega
    have cap : d*periodAt n≤periodAt n := by
      have b := Nat.mul_le_mul_right (periodAt n) (show d≤1 by omega); simpa using b
    have lo : periodAt n≤f*periodAt n := by simpa using Nat.mul_le_mul_right (periodAt n) bnd.1
    unfold writeTime loadTime start
    rw [double,Nat.add_mul,Nat.add_mul j f,Nat.mul_assoc,Nat.mul_left_comm j 2,
      Nat.mul_left_comm f 2]
    omega
  intro j
  induction j with
  | zero => simpa using hit
  | succ j ih =>
    rw [show j+1+f=j+f+1 by omega,alt,ih,raw,raw,
      show writeTime n t s (2*(j+1)+d)=periodAt (n+1)+writeTime n t s (2*j+d) by
        unfold writeTime start
        rw [double,show 2*(j+1)+d=2+(2*j+d) by omega,Nat.add_mul]; omega,
      k.front.inverts]

/-- A single flip of the written record reverses the later address
when the next station reads that very ray. -/
theorem Transfer.reverse {a : Bool} {d f : Nat} (h : Transfer x r v n t u s q a d f) (j : Nat) :
    let k := writeTime n t s (2*j+d)
    let b := loadTime (n+1) u q (j+f)
    moving (edit (moving x k) v) (b-k) v=(!address x v (n+1) u q (j+f)) := by
  intro k b
  have le : k≤b := Nat.le_of_lt (h.later j)
  have d : Rightmost (edit (moving x k) v) (moving x k) v :=
    ⟨(edit_exact _ _ _).mpr rfl,fun i gt => if_neg (by omega)⟩
  have r : moving (edit (moving x k) v) (b-k) v≠moving (moving x k) (b-k) v := (d.after _).1
  rw [←moving_add,Nat.add_sub_of_le le] at r
  change _=(!moving x b v)
  cases e : moving x b v <;> cases f : moving (edit (moving x k) v) (b-k) v <;>
    simp [e,f] at r ⊢

end Rule30.Quick.Seven.Library.Seal
