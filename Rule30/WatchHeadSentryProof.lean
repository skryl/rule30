import Rule30.WatchHeadSentryWrite
import Rule30.WatchContinue

/-! Proof interfaces for finite first-hit and permanent-silence certificates. The extra corrected-cell rows are separate diagnostic comparisons. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (ground clock build)

open Watched.Control (Gap allows after reports stable)

def outcome (x : Row) (b : Bool) (n : Nat) : Prop :=
  if b then Watched.Control.First x n else ¬Watched.alarm.eventually x

theorem verdict {x : Row} {b : Bool} {n : Nat} (e : outcome x b n) :
    Watched.alarm.eventually x ↔ b=true := by
  cases b with
  | false => exact ⟨fun h => False.elim (e h),fun v => False.elim (by contradiction)⟩
  | true =>
    change Watched.Control.First x n at e
    exact ⟨fun _ => rfl,fun _ => ⟨_,e.1⟩⟩

theorem chain {x y : Row} {m n : Nat} {b : Bool}
    (g : Gap x m y) (h : outcome y b n) : outcome x b (m+n) := by
  cases b
  · exact mt g.eventual.mp h
  exact g.completes h

def flip (x : Row) (i : Int) := trial x i (!(x i))

theorem rev (a x i : Nat) :
    flip (build (Watched.Control.ground a) x) (1+↑i)=
      build (Watched.Control.ground a) (x ^^^ 2^i) := by
  funext j
  by_cases c : j≤0
  · rw [flip,trial,if_neg (by omega),build,build,if_pos c,if_pos c]
  obtain ⟨k,rfl⟩ : ∃ k : Nat,j=1+↑k := ⟨(j-1).toNat,by omega⟩
  rw [flip,trial,Watched.Control.right,Watched.Control.right,Watched.Control.right,
    Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rw [show i=k by omega,decide_eq_true rfl,Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

def finish (b : Bool) (n x : Nat) :=
  allows n x &&
  if b then (after x n).testBit 0 else decide ((after x n)%8192∈Watched.Control.A)

theorem sealed {b : Bool} {n x : Nat} (h : finish b n x=true) :
    outcome (waiting x) b (10*n) := by
  rw [finish,Bool.and_eq_true] at h
  cases b
  · exact stable _ _ h.1 (by unfold Watched.Control.Stable;exact of_decide_eq_true h.2)
  exact reports _ _ h.1 h.2

def count (ok : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, y => ok y
  | n+1, t, y =>
    (clock t || !y.testBit 0) && count ok n (t+1) (Watched.tick (clock t) y)

theorem walk {ok : Nat → Bool} {m t y : Nat} (h : count ok m t y=true) :
    ∃ z, ok z=true ∧ Gap (build (Watched.Control.ground t) y) m
      (build (Watched.Control.ground (t+m)) z) := by
  induction m generalizing t y with
  | zero => exact ⟨_,h,Gap.refl _⟩
  | succ m ih =>
    rw [count,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
    have c : clock t=false → y.testBit 0=false := by
      intro a;exact h.1.resolve_left (by rw [a];decide)
    have q := Gap.single (Watched.Control.ground (t+1)) (clock t) y c
    rw [Watched.Control.restore] at q
    obtain ⟨z,r,e⟩ := ih h.2
    rw [show t+(m+1)=t+1+m by omega,show m+1=1+m by omega]
    exact ⟨_,r,q.trans e⟩

theorem last {ok : Nat → Bool} {m t y : Nat} (e : t+m=20) (h : count ok m t y=true) :
    ∃ z, ok z=true ∧ Gap (build (Watched.Control.ground t) y) m (waiting z) := by
  have u := walk h
  rw [e,show Watched.Control.ground 20=Watched.Control.ground 0 from
    (Watched.Control.period 10).trans (Watched.Control.period 0)] at u
  exact u

def answer (b : Bool) (n y : Nat) := count (finish b n) 7 13 y

theorem tail {b : Bool} {n y : Nat} (h : answer b n y=true) :
    outcome (build (Watched.Control.ground 13) y) b (7+10*n) := by
  obtain ⟨_,v,d⟩ := last (m:=7) (t:=13) (by decide) h
  exact chain d (sealed v)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
