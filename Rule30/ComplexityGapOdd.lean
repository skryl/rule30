import Rule30.Carrier

/-! In the frame moving left one site per tick, a permanent zero
at address j and the k-bit history just to its west determine the
entire strip through j-2k. The next bit in that history is forced
if address j-(2k+1) is also permanently low. -/
namespace Rule30.Complexity.Gap.Odd
open Carrier
set_option Elab.async false
set_option maxHeartbeats 1600000

def cell (x : Row) (j : Int) (d t : Nat) := ray x t (j-↑d)
def low (x : Row) (j : Int) := ∀t,ray x t j=false
def same (x y : Row) (j l : Int) (s t k : Nat) :=
  ∀i<k,cell x j 1 (s+i)=cell y l 1 (t+i)

theorem back (x : Row) (j : Int) (d t : Nat) :
    cell x j (d+2) t =
      (cell x j d (t+1) ^^ (cell x j (d+1) t || cell x j d t)) := by
  unfold cell
  rw [advance,show j-↑d-2=j-↑(d+2:Nat) by omega,show j-↑d-1=j-↑(d+1:Nat) by omega]
  simp [localRule,Bool.xor_assoc]

variable {x y : Row} {j l : Int} {s t k : Nat}

theorem influence (a : low x j) (b : low y l) (m : same x y j l s t k) :
    cell x j (2*k) s=cell y l (2*k) t ∧
    (cell x j (2*k+1) s=cell y l (2*k+1) t ↔
      cell x j 1 (s+k)=cell y l 1 (t+k)) := by
  induction k generalizing s t with
  | zero =>
    constructor
    · simpa [cell] using (a s).trans (b t).symm
    · rfl
  | succ k ih =>
    have p := ih (s:=s) (t:=t) (fun i h => m i (by omega))
    have q := ih (s:=s+1) (t:=t+1) (by
      intro i h
      rw [show s+1+i=s+(i+1) by omega,show t+1+i=t+(i+1) by omega]
      exact m _ (by omega))
    have r := p.2.mpr (m k (by omega))
    have e : cell x j (2*(k+1)) s=cell y l (2*(k+1)) t := by
      rw [Nat.mul_succ,back x,back y,q.1,r,p.1]
    refine ⟨e,?_⟩
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,back x,back y,
        show 2*k+1+1=2*(k+1) by omega,e,r,Bool.xor_left_inj]
    rw [show s+(k+1)=s+1+k by omega,show t+(k+1)=t+1+k by omega]
    exact q.2

theorem forced (a : low x j) (b : low y l)
    (c : low x (j-↑(2*k+1:Nat))) (d : low y (l-↑(2*k+1:Nat)))
    (m : same x y j l s t k) :
    cell x j 1 (s+k)=cell y l 1 (t+k) :=
  (influence a b m).2.mp ((c s).trans (d t).symm)

theorem determined (a : low x j) (b : low y l)
    (c : low x (j-↑(2*k+1:Nat))) (d : low y (l-↑(2*k+1:Nat)))
    (m : same x y j l s t k) (i : Nat) :
    cell x j 1 (s+i)=cell y l 1 (t+i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<k
    · exact m i h
    have p : same x y j l (s+(i-k)) (t+(i-k)) k := by
      intro v hv
      rw [Nat.add_assoc,Nat.add_assoc]
      exact ih _ (by omega)
    have e := forced a b c d p
    rwa [show s+(i-k)+k=s+i by omega,show t+(i-k)+k=t+i by omega] at e

theorem reconstruct (a : low x j) (b : low y l)
    (m : ∀i,cell x j 1 (s+i)=cell y l 1 (t+i)) (v i : Nat) :
    cell x j v (s+i)=cell y l v (t+i) := by
  let n := v/2
  have e (r : Nat) : cell x j 1 (s+i+r)=cell y l 1 (t+i+r) := by
    rw [Nat.add_assoc,Nat.add_assoc]
    exact m _
  have h := influence a b (s:=s+i) (t:=t+i) (k:=n) (fun r _ => e r)
  by_cases z : v=2*n
  · rw [z];exact h.1
  rw [show v=2*n+1 by unfold n;omega]
  exact h.2.mpr (e _)

end Rule30.Complexity.Gap.Odd
