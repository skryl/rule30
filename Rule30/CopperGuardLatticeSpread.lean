import Rule30.CopperGuardLatticeGap

/-! A recurring discrepancy causes arbitrarily many widely
separated mismatches in one snapshot. The time and width needed
are bounded in terms of recurrence gap and requested count alone. -/
namespace Rule30.Copper.GuardLattice
open Coupler.Wicket
open Coupler.Wicket.Dual (Digit cell combine target trace pass)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option maxHeartbeats 560000
set_option Elab.async false


def Recurs (x y : Row) (a : Int) (r : Nat) :=
  ∀s : Nat,∃t,s≤t ∧ t≤s+r ∧ Mark (run x t) (run y t) a 0

def horizon (r : Nat) : Nat → Nat
  | 0 => r
  | m+1 =>
    let d := 2*(2*horizon r m+1)
    r+(m+1)*d+d

variable {x y : Row} {a : Int} {r t b m : Nat}

theorem Recurs.after (h : Recurs x y a r) (t : Nat) : Recurs (run x t) (run y t) a r := by
  intro s
  obtain ⟨u,l,v,p⟩ := h (t+s)
  refine ⟨u-t,by omega,by omega,?_⟩
  rwa [←run_add,←run_add,show t+(u-t)=u by omega]

theorem Recurs.spread (h : Recurs x y a r) (m : Nat) :
    ∃t≤horizon r m,Many (run x t) (run y t) a (m+1) (horizon r m) := by
  induction m generalizing x y with
  | zero =>
    obtain ⟨u,_,l,e⟩ := h 0
    rw [horizon]
    exact ⟨u,by omega,fun _ => 0,fun _ v => ⟨Nat.zero_le _,e,fun _ p => by omega⟩⟩
  | succ m ih =>
    obtain ⟨u,_,l,e⟩ := h 0
    let b := horizon r m
    let d := 2*(2*b+1)
    change ∃t≤r+(m+1)*d+d,Many _ _ _ _ (r+(m+1)*d+d)
    rcases fill e d (m+1) with q|⟨i,p,v⟩
    · exact ⟨u,by omega,q.widen (by omega)⟩
    obtain ⟨s,k,g⟩ := ih (h.after (u+(b+1)))
    change s≤b at k
    change Many _ _ _ _ b at g
    have f := v.moves (t:=b+1+s) (by unfold d;omega)
    rw [←run_add,←run_add] at f g
    rw [←Nat.add_assoc] at f
    refine ⟨u+(b+1)+s,by unfold d;omega,(g.more (by omega) f).widen ?_⟩
    unfold d at *
    omega

theorem gradual {f : Nat → Nat} (h : ∀i<m,∀j<i,f j<f i)
    {i j : Nat} (v : i≤j) (l : j<m) : f i+j≤f j+i := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e];exact Nat.le_refl _
    have := ih (by omega) (by omega)
    have := h (j+1) l j (by omega)
    omega

theorem Recurs.sparse (h : Recurs x y a r) (m p : Nat) :
    ∃t,∃f : Nat → Nat,∀i≤m,p≤f i ∧ Mark (run x t) (run y t) a (f i) ∧
      ∀j<i,f j+p<f i := by
  obtain ⟨t,_,f,v⟩ := h.spread ((m+1)*(p+1))
  have u := fun i l => (v i l).2.2
  refine ⟨t,fun i => f ((i+1)*(p+1)),?_⟩
  intro i e
  dsimp only
  have l := Nat.mul_le_mul_right (p+1) (show i+1≤m+1 by omega)
  have k := Nat.mul_le_mul_right (p+1) (show 1≤i+1 by omega)
  rw [Nat.one_mul] at k
  refine ⟨?_,(v _ (by omega)).2.1,?_⟩
  · have := gradual u (Nat.zero_le ((i+1)*(p+1))) (by omega)
    omega
  intro j r
  have q := Nat.mul_le_mul_right (p+1) (show (j+1)+1≤i+1 by omega)
  rw [Nat.succ_mul (j+1)] at q
  have := gradual (i:=(j+1)*(p+1)) (j:=(i+1)*(p+1)) u (by omega) (by omega)
  omega

end Rule30.Copper.GuardLattice
