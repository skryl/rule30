import Rule30.WatchHeadChipIdle

/-! A finite adaptive-cone verifier for the period-15 rail. Each
hop certifies the outgoing pair at every earlier tick and checks
every completion of the unknown upper cells. -/
namespace Rule30.HeadChip
open Packet Plan.Packed Ruler
open HeadLift (Rail Quiet)

open Quad.Glider (Hops ticks safe extend after)

variable {x : Row} {j : Int} {m b n a p t : Nat}

def steady (a p : Nat) : Nat → Bool
  | 0 => true
  | t+1 => fits p a && steady (update 1 a) (p+1) t

theorem trace {s : Nat} (h : steady a p t=true) (lt : s<t) :
    fits (p+s) (evolve a s)=true := by
  induction s generalizing t p a with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      rw [steady,Bool.and_eq_true] at h
      exact h.1
  | succ s ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [steady,Bool.and_eq_true] at h
      rw [evolve,show p+(s+1)=p+1+s by omega]
      exact ih h.2 (by omega)

theorem quiet (h : Has x j n a) (u : 2*t≤n) (good : steady a p t=true) :
    Quiet x j p t := by
  intro s hs
  exact (fits_iff (after h s (m:=2) (by omega)) (Nat.le_refl _)).mp (trace good hs)

def verify (m b : Nat) (p n a : Nat) : Hops → Bool
  | [] => decide (m≤n) && agree m a b
  | (t,k)::r =>
    safe n a t k && steady a p t &&
      verify m b (p+t) (n-2*t+k) (evolve (a &&& ones n) t) r

theorem verified {r : Hops} (h : Has x j n a) (ok : verify m b p n a r=true) :
    Quiet x j p (ticks r) ∧ Has (frame x (ticks r)) j m b := by
  induction r generalizing p n a x with
  | nil =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ticks,origin]
    exact ⟨fun _ lt => by omega,h.replace ok.1 ok.2⟩
  | cons e r ih =>
    rcases e with ⟨t,k⟩
    rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
    have next := ih (extend h ok.1.1) ok.2
    have lim : 2*t≤n := by
      have c := ok.1.1
      rw [safe,Bool.and_eq_true,decide_eq_true_eq] at c
      exact c.1
    rw [ticks,add]
    refine ⟨?_,next.2⟩
    intro s hs
    by_cases lt : s<t
    · exact quiet h lim ok.1.2 s lt
    rw [show s=t+(s-t) by omega,add,←Nat.add_assoc]
    exact next.1 _ (by omega)

end Rule30.HeadChip
