import Rule30.RingChoiceLane

/-!
The successive period doublings give a different pair of signatures for
every translation by three sites in a full period. A fixed sublist on a
single ray therefore reads any desired finite word by translation alone.
-/
namespace Rule30.RingChoice
open RingScan
set_option Elab.async false
set_option maxHeartbeats 3000000

theorem factor (d u : Nat) (a : 0<u) (b : u<2^d) :
    ∃ k<d,∃ q,u=2^k+(2*2^k)*q := by
  induction d generalizing u with
  | zero => simp at b;omega
  | succ d ih =>
    by_cases z : u%2=1
    · exact ⟨0,by omega,u/2,by simp;omega⟩
    rw [Nat.pow_succ] at b
    obtain ⟨k,l,q,r⟩ := ih (u/2) (by omega) (by omega)
    refine ⟨k+1,by omega,q,?_⟩
    rw [Nat.pow_succ,show 2*(2^k*2)*q=2*(2*2^k*q) by
      rw [Nat.mul_comm (2^k) 2, Nat.mul_assoc 2 (2*2^k)]]
    omega

variable (s : Source)

noncomputable def boundary (d : Nat) := s.edge (s.stage d+1)
noncomputable def probe (b i j : Nat) := s.tape (s.stage j+1) (b+3*i)
def stride (d : Nat) := 3*2^d

theorem early {j d : Nat} (h : j≤d) : s.stage j≤s.stage d := by
  induction d with
  | zero => rw [show j=0 by omega]; exact Nat.le_refl _
  | succ d ih =>
    by_cases a : j=d+1
    · rw [a];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (later s d))

theorem rhythm (b d j : Nat) (h : boundary s d≤b) (l : j<d) :
    Repeats (s.tape (s.stage j+1)) b (2*stride j) := by
  obtain ⟨a,z⟩ := rank s j
  rw [stride,←a]
  exact (coincides z).later (Nat.le_trans (edge_order s (Nat.add_le_add_right
    (early s (Nat.le_of_lt l)) 1)) h)

theorem period (b d j : Nat) (h : boundary s d≤b) (l : j<d) :
    Repeats (s.tape (s.stage j+1)) b (stride d) := by
  obtain ⟨r,z⟩ := Nat.exists_eq_add_of_le l
  have p : stride d=2*stride j*2^r := by
    rw [z,stride,stride,Nat.pow_add,Nat.pow_succ,← Nat.mul_assoc]
    congr 1
    omega
  rw [p]
  exact (rhythm s b d j h l).multiple _

theorem distinct (d b : Nat) (h : boundary s d≤b)
    (i j : Nat) (l : i<j) (u : j<2^d) :
    signature d (probe s b) (probe s (b+1)) i ≠
      signature d (probe s b) (probe s (b+1)) j := by
  intro eq
  obtain ⟨k,r,q,v⟩ := factor d (j-i) (by omega) (by omega)
  have diff : b+3*j=b+3*i+stride k+2*stride k*q := by
    rw [stride,←Nat.mul_assoc 2 3, Nat.mul_comm 2 3,Nat.mul_assoc 3 2,
      Nat.mul_assoc 3 (2*2^k)]
    omega
  have t := (rhythm s b d k h r).multiple q
  obtain ⟨a,g⟩ := List.append_inj eq (by simp)
  have m : k∈List.range d := List.mem_range.mpr r
  have a₀ := List.map_inj_left.mp a _ m
  have a₁ := List.map_inj_left.mp g _ m
  rw [probe,probe,diff,t _ (by omega)] at a₀
  rw [probe,probe,show b+1+3*j=b+3*i+stride k+1+2*stride k*q by omega,
    t _ (by omega),show b+1+3*i=b+3*i+1 by omega] at a₁
  have bnd : s.edge (s.stage k)≤b+3*i := by
    have p := early s (Nat.le_of_lt r)
    exact Nat.le_trans (edge_order s (show s.stage k≤s.stage d+1 by omega))
      (Nat.le_trans h (by omega))
  have z := visible (rank s k).2 bnd
  rw [(rank s k).1] at z
  exact z.elim (fun e => e a₀.symm) (fun e => e a₁.symm)

theorem assign (k : Nat) (p : 0<k) (b : Nat) (h : boundary s (12*k)≤b) :
    ∃ a, b≤a ∧ a≤b+1 ∧ ∃ ix : List Nat,ix.Sublist (List.range (12*k)) ∧
      ix.length=k ∧ Free (probe s a) (2^(12*k)) ix := by
  obtain ⟨ix,t,u,v⟩ := lane k p (distinct s (12*k) b h)
  rcases v with v|v
  · exact ⟨b,by omega,by omega,ix,t,u,v⟩
  exact ⟨b+1,by omega,by omega,ix,t,u,v⟩

end Rule30.RingChoice
