import Rule30.Quad.ReachLocal
import Rule30.Quad.Remote
import Rule30.Plan.ShortAlarm

/-!
The stationary controller supplies an equal pair at every round
boundary. Consequently a high run at any fixed site ends within a
known time. This gives a path from any requested site and after
any starting time to every sufficiently late reading at site 1.
-/
namespace Rule30.Quad.Reach
open Station (Ready)
open Compact (processor)
open Rule30.Plan.ShortAlarm (EqualPair stripe)
open Remote (tick)

variable {x : Row} {b : Bool} {t s : Nat} {j : Int}

theorem retreat (x : Row) (start : s≤t) (j : Int) :
    ∃ u, s≤u ∧ u≤s+2 ∧ ∃ k≥j, Path x u k t j := by
  induction t using Nat.strongRecOn generalizing j with
  | ind t ih =>
    by_cases near : t≤s+2
    · exact ⟨t,start,near,j,Int.le_refl _,.start⟩
    obtain ⟨r,past,e⟩ := Cone.first (run x (t-3)) j
    have back (i : Int) (h : Link (run x (t-3)) r i 3 j) :
        ∃ u, s≤u ∧ u≤s+2 ∧ ∃ k≥j, Path x u k t j := by
      have a := h.delay
      rw [Nat.sub_add_cancel (by omega)] at a
      obtain ⟨u,A,B,k,hi,p⟩ := ih (t-3+r) (by omega) (by omega) i
      exact ⟨u,A,B,k,by have := h.position;omega,.push p a⟩
    exact e.elim (back _) (back _)

theorem pair (h : Ready x processor b) : EqualPair x (-1) := by
  have c := h.left
  rw [←Station.fixed] at c
  have a := (Probe.ready c h.data).2
  have high : x 0=true := a 0 (by decide)
  have next : localRule (x (-1)) (x 0) (x 1)=false := a 1 (by decide)
  rw [localRule,high,Bool.true_or,Bool.xor_true,Bool.not_eq_false'] at next
  exact next.trans high.symm

theorem zero (h : Ready x processor b) (s i : Nat) :
    ∃ u, s≤u ∧ u≤s+i+273 ∧ run x u (1+↑i)=false := by
  let a := (s+271)/272
  have e := pair (h.forever a)
  have e' : EqualPair (run x (a*272)) (-1) := e
  apply Classical.byContradiction
  intro fail
  have allHigh (r : Nat) (hr : r≤i+2) :
      run (run x (a*272)) r (1+↑i)=true := by
    rw [←run_add]
    cases v : run x (a*272+r) (1+↑i) with
    | true => rfl
    | false =>
      exfalso
      exact fail ⟨_,by unfold a;omega,by unfold a;omega,v⟩
  exact stripe _ allHigh _ (by omega) (by omega) e'

theorem neighbor (h : Ready x processor b) (s i : Nat) (late : s+i+278≤t) :
    Higher x s t (1+↑i) := by
  obtain ⟨u,after,early,low⟩ := zero h s i
  obtain ⟨v,le,p⟩ := cross low (show u+5≤t by omega)
  exact ⟨v,by omega,p⟩

def cost : Nat → Nat
  | 0 => 0
  | n+1 => cost n+n+278

theorem quadratic (n : Nat) : 2*cost n = n*(n+555) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cost,Nat.mul_add,Nat.mul_add,ih,Nat.succ_mul n (n+1+555),Nat.add_assoc n 1 555,
      show 1+555=555+1 by decide,←Nat.add_assoc n 555 1,Nat.mul_add n (n+555) 1]
    omega

theorem to_site_one (h : Ready x processor b) (s n : Nat) (late : s+cost n≤t) :
    ∃ u≥s, Path x u (1+↑n) t 1 := by
  induction n generalizing s with
  | zero => exact ⟨t,by rw [cost] at late;omega,.start⟩
  | succ n ih =>
    rw [cost] at late
    obtain ⟨v,hv,p⟩ := ih (s+n+278) (by omega)
    obtain ⟨u,hu,q⟩ := neighbor h s n hv
    rw [show (1:Int)+↑(n+1)=1+↑n+1 by omega]
    exact ⟨u,hu,q.thenPath p⟩

/-- All links are checked on one orbit. The destination is always the
ordinary fixed detector, including negative samples. -/
theorem to_alarm (h : Ready x processor b) (s n r : Nat)
    (late : s+cost n≤tick r) :
    (∃ u≥s, Path x u (1+↑n) (tick r) 1) ∧
    Compact.Phase (run x (tick r)) ∧
    (Compact.alarm.fires (run x (tick r)) ↔ run x (tick r) 1=true) := by
  have p := (Compact.phase_iff h (tick r)).mpr ⟨r,rfl⟩
  refine ⟨to_site_one h s n late,p,?_⟩
  rw [Compact.fires,and_iff_right p]

theorem unbounded (h : Ready x processor b) (s n : Nat) :
    ∃ m, ∀ r≥m, ∃ u≥s, Path x u (1+↑n) (tick r) 1 := by
  refine ⟨s+cost n,fun r hr => to_site_one h _ _ ?_⟩
  unfold tick
  omega

end Rule30.Quad.Reach
