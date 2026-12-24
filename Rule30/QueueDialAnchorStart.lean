import Rule30.QueueDialAnchorSeed

/-! Begin two sites west of the pair's right edge. Move west one
site per tick and read the first high. It is exactly the rightmost
effect of the isolated high at the other end of the gap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
open Pulse (Word)
open Gong (release)
open Ruler (frame)
open Ripple (Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

variable (w : Word)

theorem cone (t : Nat) (i : Int) (h : ↑t≤i) (e : i+↑t≤↑(body w)) :
    run (code.row w) t i=decide (i=↑t) := by
  induction t generalizing i with
  | zero =>
    rw [run,encoded,patch,span]
    exact decide_eq_decide.mpr (by omega)
  | succ t ih =>
    rw [run,Rule30.step,ih _ (by omega) (by omega),ih _ (by omega) (by omega),
      ih _ (by omega) (by omega),decide_eq_false (show i≠↑t by omega),
      decide_eq_false (show i+1≠↑t by omega)]
    simp only [localRule,Bool.false_or,Bool.xor_false]
    exact decide_eq_decide.mpr (by omega)

def probe (x : Row) (t : Nat) := run x t (-2-↑t)

def trigger (x : Row) (t : Nat) :=
  probe x t=true ∧ ∀k<t,probe x k=false

theorem reading (t : Nat) (e : 2*t≤body w) :
    probe (seed w) t=decide (2*t=body w) := by
  rw [probe,seed,seen,span,cone _ _ _ (by omega) (by omega)]
  exact decide_eq_decide.mpr (by omega)

theorem first (t : Nat) : trigger (seed w) t ↔ 2*t=body w := by
  have h := Queue.twice w
  constructor
  · rintro ⟨g,f⟩
    by_cases l : body w/2<t
    · have y := f _ l
      rw [reading w _ (by omega),decide_eq_true h] at y;contradiction
    rw [reading w _ (by omega),decide_eq_true_eq] at g
    exact g
  intro g
  exact ⟨(reading w t (by omega)).trans (decide_eq_true g),fun k l =>
    (reading w k (by omega)).trans (decide_eq_false (by omega))⟩

def meet (s m u : Nat) :=
  s≤u ∧ u-s=m+Orbit.west u ∧ ∀v<u,s≤v → v-s<m+Orbit.west v

def bounce (s m t : Nat) :=
  ∃u,meet s m u ∧ t=u+Orbit.west u

theorem caught (s m u : Nat) : meet s m u ↔ u=2*(s+m) := by
  unfold meet Orbit.west
  constructor
  · rintro ⟨e,h,f⟩
    by_cases l : 2*(s+m)<u
    · have := f _ l (by omega);omega
    omega
  exact fun g => ⟨by omega,by omega,fun v h e => by omega⟩

theorem bounced (s m t : Nat) : bounce s m t ↔ t=3*(s+m) := by
  simp only [bounce,caught]
  constructor
  · rintro ⟨u,rfl,e⟩;unfold Orbit.west at e;omega
  exact fun h => ⟨_,rfl,by unfold Orbit.west;omega⟩

def marker (x : Row) (m u : Nat) :=
  ∃a t,trigger x a ∧ a+2≤m ∧ bounce a (m-2-a) t ∧ bounce (t+2) 0 u

theorem marked (u : Nat) :
    marker (seed w) (span w) u ↔ u=3*span w+6*body w := by
  simp only [marker,first,bounced,span]
  constructor
  · rintro ⟨a,t,h,f,g,e⟩;omega
  have h := Queue.twice w
  exact fun g => ⟨_,3*body w,h,by omega,by omega,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
