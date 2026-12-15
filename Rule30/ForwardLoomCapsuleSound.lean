import Rule30.ForwardLoomCapsuleReject

/-! The first packet and the first missed beat use the entire
ordinary orbit. No receiver trigger is supplied. -/
namespace Rule30.ForwardLoom.Capsule
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Watched.Control (First)
open Watched.Control.Seven.Edge.Sound (Break Rings failure quiet normal)
open Beacon (Stable)

def date (n : Nat) := 23256+1677*n

variable (n : Nat)

theorem earlier (i : Nat) (l : i<866) :
    ¬Watched.alarm.fires (run (board n true) i) := by
  have d := (Canal.inspected tracked (origin n)).1.dark (13*n) i l
  rw [show origin n-41*↑(13*n:Nat)=0 by unfold origin;omega] at d
  exact fun h => d ((Canal.atZero _).mp h)

theorem send :
    Canal.trace (medium n) (pin n) 4 72 ∧
    Canal.Pulse (run (board n true) 938) (pin n) := by
  rw [show 938=866+72 from rfl,run_add,landed]
  exact Canal.signal (t:=4) (z:=code) (k:=72) (by decide +kernel) (pin n)

theorem arrival : First (board n true) (date n-1) ∧
    Canal.Pulse (run (board n true) (date n-1)) 0 := by
  obtain ⟨a,p⟩ := send n
  rw [show 938=866+72 from rfl,run_add,landed] at p
  have u := Canal.deliver a p (173+13*n)
  rw [show pin n-41*↑(173+13*n:Nat)=0 by unfold pin origin;omega] at u
  rw [show date n-1=866+(72+129*(173+13*n)) by unfold date;omega,run_add,landed]
  refine ⟨⟨by rw [run_add,landed];exact (Canal.atZero _).mpr u.1.1,?_⟩,u.2⟩
  intro i l
  by_cases v : i<866
  · exact earlier n i v
  rw [show i=866+(i-866) by omega,run_add,landed]
  exact fun h => u.1.2 _ (by omega) ((Canal.atZero _).mp h)

theorem report : Break (board n true) (date n) := by
  have h := failure (entrance n true) (arrival n).1 (by unfold date;omega) (by unfold date;omega)
  rwa [show date n-1+1=date n by unfold date;omega] at h

theorem never : Rings (board n false) := quiet (entrance n false) (suppressLow n)

theorem writerVeto : Rings (flip (board n true) (parent n)) := by
  rw [switch];exact never n

def trial (n s : Nat) (x : Row) (t : Nat) :=
  if t<s then run (board n true) t else run x (t-s)

theorem stable {s : Nat} {x : Row} (l : s≤866) (h : Canal.Lower x 0 s) (u : refused x) :
    Stable (trial n s x) := by
  intro t
  by_cases q : t<s
  · rw [trial,if_pos q]
    exact (report n).before _ (by unfold date;omega)
  rw [trial,if_neg q]
  have v := Beacon.consistent h (t:=t-s) (fun i _ f => u ⟨_,f⟩)
  rw [show s+(t-s)=t by omega] at v
  exact normal v

theorem continuation {s p z : Nat} {b : Int} (l : s≤866)
    (h : ∃j : Nat,b=41*↑j ∧ (p+j)%13=s%13)
    (u : refused (Canal.lay b p z)) : Stable (trial n s (Canal.lay b p z)) := by
  obtain ⟨j,e,a⟩ := h
  have r : ∀k : Nat,Canal.Lower (Canal.lay b p z) (b-41*↑k) (p+k) := by
    intro k
    induction k with
    | zero => simp;exact Canal.lower _ _ _
    | succ k ih =>
      rw [show b-41*↑(k+1:Nat)=b-41*↑k-41 by omega,show p+(k+1)=p+k+1 by omega]
      exact ih.west
  have v := r j
  rw [show b-41*↑j=0 by omega] at v
  exact stable n l (v.phase a) u

end Rule30.ForwardLoom.Capsule
