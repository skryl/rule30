import Rule30.RingGrowth

/-!
At a doubling, every zero in the old word is a point of maximal
phase contrast. The outputs a period apart differ there. Even away
from zeros, two consecutive output bits always distinguish the phases.
-/
namespace Rule30.RingScan
open Carry

variable {x y : Tape} {n p i j : Nat}

def replace (x : Tape) (k : Nat) (b : Bool) : Tape := fun i =>
  if i=k then b else x i

theorem before (e : ∀ k<i,x k=y k) : state x i=state y i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [state,state,ih (fun _ hk => e _ (by omega)),e i (by omega)]

theorem follow (key : state x i=state y j) (same : ∀ k,x (i+k)=y (j+k)) :
    ∀ k, state x (i+k)=state y (j+k) := by
  intro k
  induction k with
  | zero => exact key
  | succ k ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc j,state,state,ih,same]

theorem two_bits (x : Tape) (i : Nat) :
    state x (i+2) = if scan x (i+1) then hot else if scan x i then warm else cold := by
  change state x (i+1+1)=_
  rw [scan,scan,state]
  cases state x (i+1) <;> cases x (i+1) <;> rfl

theorem at_zero (x : Tape) (hz : x i=false) :
    state x (i+1)=if scan x i then hot else cold := by
  rw [scan,state,hz]
  cases state x i <;> rfl

variable {s : Source}

theorem coincides (d : s.Doubles n) :
    Repeats (s.tape (n+1)) (s.edge (n+1)) (2*s.size n) := by
  have h := (ring s (n+1)).stable
  rwa [d] at h

theorem far (n : Nat) : s.edge n≤s.edge (n+1) := edge_order s (by omega)

theorem opposite (d : s.Doubles n) (hi : s.edge n≤i) :
    state (s.tape n) (i+s.size n) ≠ state (s.tape n) i := by
  intro h
  exact excludes d ⟨_,(ring s n).stable.lock hi h⟩

theorem visible (d : s.Doubles n) (hi : s.edge n≤i) :
    s.tape (n+1) (i+s.size n)≠s.tape (n+1) i ∨
    s.tape (n+1) (i+s.size n+1)≠s.tape (n+1) (i+1) := by
  by_cases h : s.tape (n+1) (i+s.size n)≠s.tape (n+1) i
  · exact .inl h
  right
  intro h₁
  have h₀ := Classical.byContradiction h
  rw [issue] at h₁ h₀
  apply opposite d (i:=i+2) (by omega)
  rw [show i+2+s.size n=i+s.size n+2 by omega,two_bits,two_bits,h₀,h₁]

theorem contrast (d : s.Doubles n) (hi : s.edge n≤i) (hz : s.tape n i=false) :
    s.tape (n+1) (i+s.size n)=(!s.tape (n+1) i) := by
  have z : s.tape n (i+s.size n)=false := ((ring s n).stable i hi).trans hz
  have a := opposite d (i:=i+1) (by omega)
  rw [show i+1+s.size n=i+s.size n+1 by omega,at_zero _ hz,at_zero _ z] at a
  rw [issue]
  cases h : scan (s.tape n) i <;> cases k : scan (s.tape n) (i+s.size n) <;>
    rw [h,k] at a <;> first | rfl | exact False.elim (a rfl)

structure Source.Anchor (n i : Nat) : Prop where
  old : s.tape n i=false
  new : s.tape (n+1) i=false

theorem anchor (d : s.Doubles n) (b : Nat) (hb : s.edge n≤b) :
    ∃ i,b≤i ∧ i<b+2*s.size n ∧ s.Anchor n i := by
  obtain ⟨k,hk,lt,z⟩ := ((ring s n).stable.later hb).zero (ring s n).least.1 (mixed s n)
  cases y : s.tape (n+1) k
  · exact ⟨k,hk,by omega,z,y⟩
  have a := contrast d (Nat.le_trans hb hk) z
  rw [y] at a
  exact ⟨k+s.size n,by omega,by omega,((ring s n).stable _ (by omega)).trans z,a⟩

theorem launch (d : s.Doubles n) (hi : s.edge n≤i) (a : s.Anchor n i) (b : Bool) :
    ∀ k≥i, scan (replace (s.tape n) i b) k =
      s.tape (n+1) (k+if b then s.size n else 0) := by
  intro k hk
  cases b with
  | false =>
    have eq : replace (s.tape n) i false=s.tape n := by
      funext u
      rw [replace]
      split
      · subst u;exact a.old.symm
      rfl
    rw [eq]
    rfl
  | true =>
    let x := s.tape n
    let w := replace x i true
    have c : state w i=state x i := before (fun _ h => if_neg (by omega))
    have z : x (i+s.size n)=false := ((ring s n).stable _ hi).trans a.old
    have e : state x (i+s.size n+1)=hot := by
      rw [at_zero _ z]
      have f := contrast d hi a.old
      rw [a.new] at f
      exact if_pos f
    have f : state x i=cold := by
      have v : scan x i=false := a.new
      rw [scan,state,show x i=false from a.old] at v
      cases k : state x i <;> rw [k] at v <;> first | rfl | contradiction
    have g : state w (i+1)=state x (i+s.size n+1) := by
      rw [e,state,c,f,show w i=true by simp [w,replace]]
      rfl
    have u := follow g (fun l => by
      rw [show w (i+1+l)=x (i+1+l) from if_neg (by omega),
        show i+s.size n+1+l=i+1+l+s.size n by omega]
      exact ((ring s n).stable _ (by omega)).symm) (k-i)
    rw [show i+1+(k-i)=k+1 by omega,
      show i+s.size n+1+(k-i)=k+s.size n+1 by omega] at u
    exact congrArg Carry.bit u

end Rule30.RingScan
