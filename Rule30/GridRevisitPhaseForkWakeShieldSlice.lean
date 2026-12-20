import Rule30.GridRevisitPhaseForkWakeShield

/-! A prefix of a successful flight certificate is itself a
certificate for the full width retained at that earlier date.
This lets the detector inspect sites deep inside the certified strip. -/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
open HiddenFollow.Phase HiddenTile
open Ruler (frame)
open LampStop.Borrow.Toggle (Probe.marker)
open LampStop.Borrow.Toggle
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option exponentiation.threshold 4096
open Packet (evolve Has)
open Fir (view)
open TagRelay.Sixteen
open Plan.Packed (update)

def span (b : Nat) : Nat → Nat → Nat → Nat
  | 0,n,_ => n
  | r+1,n,c => span b r (n-2+(c &&& 7)) (c >>> b)

variable {x : Row} {j i : Int} {a n c m u t w b k r v : Nat}

theorem seven (h : Seven.check w v t n a m c=true) (l : r≤t) :
    Seven.check (span 131 r n c) (evolve a r) r n a m c=true := by
  induction r generalizing t n a m c with
  | zero => simp [Seven.check,span,evolve,Packet.agree]
  | succ r ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [Seven.check,Bool.and_eq_true] at h ⊢
      rw [span,evolve]
      exact ⟨h.1,ih h.2 (by omega)⟩

theorem sevenAt (q : Strip x j n a) (h : Seven.check w v t n a 0xffffffffffffffffffffffffffffffff c=true)
    (l : r≤t) : Strip (frame x r) j (span 131 r n c) (evolve a r) := by
  have y : Has (view x j) 0 n a := by
    intro f e
    rw [view,Int.zero_add]
    exact (q f e).symm
  have z := ((Seven.begin y).advance (seven h l)).1
  rw [Tap.plane] at z
  intro f e
  have g := z f e
  rw [Int.zero_add] at g
  exact g.symm

theorem six (h : Ending.check w v t n a m c=true) (l : r≤t) :
    Ending.check (span 67 r n c) (evolve a r) r n a m c=true := by
  induction r generalizing t n a m c with
  | zero => simp [Ending.check,span,evolve,Packet.agree]
  | succ r ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [Ending.check,Bool.and_eq_true] at h ⊢
      rw [span,evolve]
      exact ⟨h.1,ih h.2 (by omega)⟩

theorem sixAt (q : Strip x j n a) (h : Ending.check w v t n a 0xffffffffffffffff c=true)
    (l : r≤t) : Strip (frame x r) j (span 67 r n c) (evolve a r) := by
  have y : Has (view x j) 0 n a := by
    intro f e
    rw [view,Int.zero_add]
    exact (q f e).symm
  have z := ((Ending.begin y).advance (six h l)).1
  rw [Tap.plane] at z
  intro f e
  have g := z f e
  rw [Int.zero_add] at g
  exact g.symm

def test (a h : Nat) := (List.range (h/272+1)).all fun q =>
  (a >>> (h-272*q))%2^28 != Probe.marker
def scan (b : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_ => true
  | r+1,h,n,a,c => decide (h+28≤n) && test a h &&
      scan b r (h-1) (n-2+(c &&& 7)) (update 1 a) (c >>> b)

theorem within {h : Nat} (g : scan b t h n a c=true) (l : r<t) (p : u+272*k+r=h) :
    u+28≤span b r n c ∧ (evolve a r >>> u)%2^28≠Probe.marker := by
  induction r generalizing t h n a c with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      rw [scan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
      have z := List.all_eq_true.mp g.1.2 k (List.mem_range.mpr (by omega))
      rw [bne_iff_ne,show h-272*k=u by omega] at z
      exact ⟨by rw [span];omega,z⟩
  | succ r ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [scan,Bool.and_eq_true] at g
      rw [span,evolve]
      exact ih g.2 (by omega) (by omega)

theorem avoids {h : Nat} (q : Strip (frame x r) j (span b r n c) (evolve a r))
    (g : scan b t h n a c=true) (l : r<t) (p : u+272*k+r=h) :
    ¬Match (frame x r) (j+↑u) := by
  obtain ⟨f,e⟩ := within g l p
  intro m
  have z := window q (by omega) (by omega) m
  rw [show (j+↑u-j).toNat=u by omega] at z
  exact e z

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
