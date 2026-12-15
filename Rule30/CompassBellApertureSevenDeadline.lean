import Rule30.CompassBellApertureSevenClose

/-!
All first reports before the cutoff survive. If the detector was
quiet throughout that interval then the modified installation is
silent forever. The two outcomes lead to a physical XOR.
-/
namespace Rule30.Watched.Control.Seven.Edge

def Stable (s : Row) := ∀ i : Int,i≤0 → s i=wall 0 i

variable {s : Row} {d t r : Nat}

theorem follows (h : Stable s) (p : ∀ i<d,¬alarm.fires (run s i)) (n : Nat) :
    run (window 0 (d+n) s) d=window d n (run s d) ∧
      ∀ i : Int,i≤0 → run s d i=wall d i := by
  induction d generalizing n with
  | zero => rw [Nat.zero_add];exact ⟨rfl,h⟩
  | succ d ih =>
    obtain ⟨a,b⟩ := ih (fun i l => p i (by omega)) (n+1)
    have u : Live d (run s d) := ⟨b,p d (by omega)⟩
    rw [show d+1+n=d+(n+1) by omega,run,a,pass u]
    exact ⟨rfl,restores u⟩

theorem honors (h : Stable s) (p : ∀ i<d,¬alarm.fires (run s i)) (l : d<r) :
    alarm.fires (run (window 0 r s) d) ↔ alarm.fires (run s d) := by
  obtain ⟨n,a⟩ : ∃ n,r=d+(n+1) := ⟨r-d-1,by omega⟩
  obtain ⟨u,v⟩ := follows h p (n+1)
  rw [a,u]
  exact event (by rw [v _ (by decide),←left d 0 (by decide : (0:Int)≤0),center]) _

theorem kept (h : Stable s) (a : First s t) (l : t<r) :
    First (window 0 r s) t :=
  ⟨(honors h a.2 l).mpr a.1,fun i q b =>
    a.2 _ q ((honors h (fun j u => a.2 _ (by omega)) (by omega : i<r)).mp b)⟩

theorem muted (h : Stable s) (p : ∀ i<r,¬alarm.fires (run s i)) :
    ¬alarm.eventually (window 0 r s) := by
  rintro ⟨j,g⟩
  by_cases e : j<r
  · exact p j e ((honors h (fun i l => p _ (by omega)) e).mp g)
  obtain ⟨a,_⟩ := follows h p 0
  rw [Nat.add_zero] at a
  rw [show j=r+(j-r) by omega,run_add,a] at g
  exact (already r (run s r)).silent ⟨_,g⟩

def xorRow (n : Nat) (a b : Bool) := window 0 (cutoff n+1) (pairRow n a b)

theorem fixed (n : Nat) (a b : Bool) : Stable (pairRow n a b) := by
  intro i l
  have u : i≠near n := by unfold near;omega
  have v : i≠far n := by unfold far;omega
  cases a <;> cases b <;> simp [pairRow,flip,u,v]

theorem exclusive (n : Nat) (a b : Bool) :
    if a=b then ¬alarm.eventually (xorRow n a b)
    else First (xorRow n a b) ((if a then 1771 else 1911)+70*n) := by
  split
  · rename_i e
    exact muted (fixed n a b) (fun i l u => ((xorBy n a b).mp ⟨i,by omega,u⟩) e)
  rename_i e
  cases a <;> cases b
  · contradiction
  · exact kept (fixed n false true) (firstFar n) (by unfold cutoff;omega : 1911+70*n<cutoff n+1)
  · exact kept (fixed n true false) (firstNear n) (by unfold cutoff;omega : 1771+70*n<cutoff n+1)
  contradiction

end Rule30.Watched.Control.Seven.Edge
