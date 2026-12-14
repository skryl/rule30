import Rule30.QuickLibraryRankPair

/-!
A bounded search locates every address. On the original input the
first positive scan of level k starts at launch 2^k. All positive
launches, without exception, have the indicated first disagreement.
-/
namespace Rule30.Quick.Seven.Library.Rank
open Braid Seal Courier

def find (x y : Row) (j : Int) : Nat → Int
  | 0 => j
  | n+1 => if x j=y j then find x y (j-1) n else j

def marker (x : Row) (j : Int) (n : Nat) :=
  find x (moving x (periodAt n)) (j+9) (9+2*periodAt n)

variable {x y : Row} {j r : Int} {n : Nat} {i l b : Bool}

theorem found (h : Rightmost x y r) (k : Nat) (le : r≤j) (ge : j-↑k≤r) :
    find x y j k=r := by
  induction k generalizing j with
  | zero => rw [find]; omega
  | succ k ih =>
    by_cases f : r=j
    · subst j; rw [find,if_neg h.1]
    rw [find,if_pos (h.2 _ (by omega))]
    exact ih (by omega) (by omega)

theorem location (e : Patch x j (j+9)) (n : Nat) :
    let r := marker x j n
    j-2*↑(periodAt n)≤r ∧ r≤j+9-↑n ∧ Flip x (periodAt n) r := by
  obtain ⟨v,a,d,m⟩ := e.locate n
  have f : marker x j n=v := found m _ (by omega) (by omega)
  dsimp only
  rw [f]
  exact ⟨a,d,m⟩

theorem marked (a : Seal.phase 0 j=64) (i l b : Bool) (n : Nat) (big : 1478≤n) :
    let x := Courier.seed j i l b
    ∃ t h, Memory x j (marker x j n) i l b n t h := by
  obtain ⟨v,_,t,h,g⟩ := Courier.memory a i l b n big
  have eq := Rightmost.unique g.station.front (location (Courier.patch a i l b) n).2.2
  rw [eq] at g
  exact ⟨t,h,g⟩

theorem odd (h : Flip x (periodAt n) r) (m : Nat) :
    Rightmost x (Courier.visit x n (2*m+1)) r := by
  have o (m : Nat) : Courier.visit x n (2*m) r=x r := by
    induction m with
    | zero => simp [Courier.visit]
    | succ m ih =>
      unfold Courier.visit at *
      rw [show (2*(m+1))*periodAt n=periodAt n+(periodAt n+(2*m)*periodAt n) by
        rw [Nat.mul_succ,Nat.add_mul,Nat.two_mul (periodAt n)]; omega,h.inverts,h.inverts,ih]
      simp
  refine ⟨?_,fun v gt => ?_⟩
  · have g := o m
    unfold Courier.visit at *
    rw [show (2*m+1)*periodAt n=periodAt n+(2*m)*periodAt n by rw [Nat.succ_mul]; omega,
      h.inverts,g]
    simp
  simpa [Courier.visit] using (h.returns 0 (2*m+1) v gt).symm

theorem level (x : Row) (n k m : Nat) :
    Courier.visit x n (m*2^k)=Courier.visit x (n+k) m := by
  unfold Courier.visit periodAt
  rw [Nat.pow_add]
  simp only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]

theorem factor (m : Nat) (positive : 0<m) : ∃ k v : Nat, m=(2*v+1)*2^k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases e : m%2=0
    · obtain ⟨k,v,h⟩ := ih (m/2) (by omega) (by omega)
      exact ⟨k+1,v,by rw [Nat.pow_succ,←Nat.mul_assoc,←h]; omega⟩
    exact ⟨0,m/2,by rw [Nat.pow_zero,Nat.mul_one]; omega⟩

theorem descent (a : Seal.phase 0 j=64) (i l b : Bool) (big : 1478≤n) (k : Nat) :
    let x := Courier.seed j i l b
    marker x j (n+k)≤marker x j n-↑k := by
  intro x
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨_,_,h⟩ := marked a i l b (n+k) (by omega)
    obtain ⟨_,_,g⟩ := marked a i l b (n+k+1) (by omega)
    have lt : marker x j (n+k+1)<marker x j (n+k) := h.station.lower g.station
    rw [←Nat.add_assoc]
    omega

theorem hit (a : Seal.phase 0 j=64) (i l b : Bool) (big : 1478≤n) (k m : Nat) :
    let x := Courier.seed j i l b
    let y := Courier.visit x n ((2*m+1)*2^k)
    let r := marker x j (n+k)
    Rightmost x y r ∧ First y j r := by
  obtain ⟨t,h,g⟩ := marked a i l b (n+k) (by omega)
  dsimp only
  rw [level]
  exact ⟨odd g.station.front _,detect a g.program.2.1 (odd g.station.front _)⟩

theorem all_launches (a : Seal.phase 0 j=64) (i l b : Bool) (big : 1478≤n)
    (m : Nat) (pos : 0<m) :
    let x := Courier.seed j i l b
    ∃ k v, m=(2*v+1)*2^k ∧ First (Courier.visit x n m) j (marker x j (n+k)) := by
  obtain ⟨k,v,e⟩ := factor m pos
  exact ⟨k,v,e,by rw [e]; exact (hit a i l b big k v).2⟩

end Rule30.Quick.Seven.Library.Rank
