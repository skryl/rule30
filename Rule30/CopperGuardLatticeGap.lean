import Rule30.CopperGuardLatticeRow

/-! A recurring discrepancy forces arbitrarily many simultaneous
discrepancies to its east. No periodicity is needed. A long enough
clean interval transports its last preceding discrepancy east at
speed one while further differences can reappear behind it. -/
namespace Rule30.Copper.GuardLattice
open Coupler.Wicket
open Coupler.Wicket.Dual (Digit cell combine target trace pass)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option maxHeartbeats 560000
set_option Elab.async false


def Mark (x y : Row) (a : Int) (k : Nat) := x (a+↑k)≠y (a+↑k)
def Gap (x y : Row) (a : Int) (i d : Nat) :=
  Mark x y a i ∧ ∀j,i<j → j≤i+d → ¬Mark x y a j
def Many (x y : Row) (a : Int) (m b : Nat) :=
  ∃f : Nat → Nat,∀i<m,f i≤b ∧ Mark x y a (f i) ∧ ∀j<i,f j<f i

variable {x y : Row} {a : Int} {i m b d t : Nat}

theorem Many.more (h : Many x y a m b) (l : b<i) (v : Mark x y a i) :
    Many x y a (m+1) i := by
  obtain ⟨f,g⟩ := h
  refine ⟨fun j => if j=m then i else f j,?_⟩
  intro j u
  dsimp only
  by_cases e : j=m
  · rw [if_pos e]
    refine ⟨Nat.le_refl _,v,?_⟩
    intro k r
    rw [if_neg (by omega)]
    exact Nat.lt_of_le_of_lt (g k (by omega)).1 l
  rw [if_neg e]
  obtain ⟨r,p,w⟩ := g j (by omega)
  refine ⟨by omega,p,?_⟩
  intro k z
  rw [if_neg (by omega)]
  exact w _ z

theorem Many.widen (h : Many x y a m b) (l : b≤d) : Many x y a m d := by
  obtain ⟨f,g⟩ := h
  exact ⟨f,fun i u => ⟨Nat.le_trans (g i u).1 l,(g i u).2⟩⟩

theorem Gap.moves (h : Gap x y a i d) (l : 2*t≤d) :
    Mark (run x t) (run y t) a (i+t) := by
  induction t with
  | zero => exact h.1
  | succ t ih =>
    have agree (k : Int) (p : a+↑(i+t)<k) (u : k≤a+↑(i+t)+2) :
        run x t k=run y t k := by
      apply light_cone
      intro j f r
      have v := h.2 (j-a).toNat (by omega) (by omega)
      rw [Mark,ne_eq,Classical.not_not,show a+↑(j-a).toNat=j by omega] at v
      exact v
    rw [Mark,show a+↑(i+(t+1))=a+↑(i+t)+1 by omega,
      run,run,step,step,Int.add_sub_cancel,agree (a+↑(i+t)+1) (by omega) (by omega),
      agree (a+↑(i+t)+1+1) (by omega) (by omega),localRule,localRule,ne_eq,Bool.xor_left_inj]
    exact ih (by omega)

theorem fill (h : Mark x y a 0) (d m : Nat) :
    Many x y a (m+1) (m*d) ∨ ∃i≤m*d,Gap x y a i d := by
  induction m with
  | zero =>
    exact .inl ⟨fun _ => 0,fun _ r => ⟨Nat.zero_le _,h,fun _ l => by omega⟩⟩
  | succ m ih =>
    rw [Nat.succ_mul]
    rcases ih with ⟨f,g⟩|⟨i,l,v⟩
    · obtain ⟨e,r,_⟩ := g m (by omega)
      by_cases p : ∃k,f m<k ∧ k≤f m+d ∧ Mark x y a k
      · obtain ⟨k,s,b,w⟩ := p
        have v : Many x y a (m+1) (f m) := by
          refine ⟨f,?_⟩
          intro j l
          refine ⟨?_,(g _ l).2⟩
          by_cases z : j=m
          · rw [z];exact Nat.le_refl _
          exact Nat.le_of_lt ((g m (by omega)).2.2 j (by omega))
        exact .inl ((v.more s w).widen (by omega))
      exact .inr ⟨f m,by omega,r,fun k l b w => p ⟨k,l,b,w⟩⟩
    exact .inr ⟨i,by omega,v⟩

end Rule30.Copper.GuardLattice
