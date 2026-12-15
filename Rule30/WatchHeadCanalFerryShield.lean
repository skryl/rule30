import Rule30.WatchHeadCanalFerryChannel

/-! An arbitrary number of blocks allow simultaneous fresh
exterior cells on all eleven phases. This implies the earlier
intermediate-contact intervention relation, including its
oscillator and negative guarantees. -/
namespace Rule30.Cable.Ferry.Channel
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Center.Reverse (word)
open Center (word_bit)
variable {x z : Row} {y : Nat → Row} {k : Nat} {m : Int}

theorem Front.equal (f : Front y m) (h : word (y 0) (m-22) 22=plate) :
    Below (y 11) (run (y 0) 11) (m-2) := by
  intro i l
  by_cases e : i<m-11
  · have a : Sluice.Front y m 11 := by
      intro t s j g
      apply f t s
      have b := (bounds ⟨t,s⟩).2
      change 23≤2*(t+1)+width (t+1) at b
      unfold edge;omega
    exact a.west (x:=y 0) (fun _ _ => rfl) 11 (by decide) i e
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=m-11+↑j := ⟨(i-(m-11)).toNat,by omega⟩
  rw [←word_bit (y 11) (m-11) (show j<9 by omega),←word_bit (run (y 0) 11) (m-11) (show j<9 by omega),
    f.packet h,(ordinary (y 0) m).packet h,run]

theorem rebase (q : Transit x m k z) {w : Row} (a : Below x w (m+1)) : Transit w m k z := by
  cases q with
  | stop e => exact .stop (fun i l => (e i l).trans (a i l))
  | go e b c => exact .go (fun i l => (e i l).trans (a i l)) b c

def Stream (y : Nat → Row) (m : Int) (k : Nat) :=
  ∀i<k,Front (fun t => y (11*i+t)) (m-3*↑i)

theorem Stream.transit (q : Stream y m k) (h : Ready (y 0) m k) :
    Transit (y 0) m k (y (11*k)) := by
  induction k generalizing m y with
  | zero => exact .stop (fun _ _ => rfl)
  | succ k ih =>
    have a : Front y m := by simpa using q 0 (by omega)
    have e := a.equal h.window
    let p := fun t => y (11+t)
    have b : Stream p (m-3) k := by
      intro i l
      have f := q (i+1) (by omega)
      rw [show m-3*↑(i+1:Nat)=m-3-3*↑i by omega] at f
      unfold p
      simp only [show 11*(i+1)=11+11*i by omega,Nat.add_assoc] at f
      exact f
    have r : Ready (p 0) (m-3) k := h.step.lower (fun i l => e i (by omega))
    have v := rebase (ih b r) (w:=run (y 0) 11)
      (fun i l => e i (by omega))
    unfold p at v
    rw [show 11*(k+1)=11+11*k by omega]
    rw [show 11=4+7 from rfl,run_add] at v
    exact .go (u:=y 0) (v:=run (y 0) 4) (fun _ _ => rfl) (fun _ _ => rfl) v

theorem Stream.held (q : Stream y m k) (h : Held (y 0) m) :
    Held (y (11*k)) (m-3*↑k) ∧ y (11*k) (m-3*↑k)=y 0 m :=
  (q.transit (fun i _ l => h i l)).forever h

end Rule30.Cable.Ferry.Channel

namespace Rule30.SparseTag.Tide.Ferry
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost)
open Cable.Ferry.Channel (Stream)
open Cable.Dual.Guard (Silent)
set_option maxRecDepth 4500

theorem shield (B : Nat) (xs : Bits) (n : Nat) (b : Bool)
    (a : size xs.length n≤B) {y : Nat → Row}
    (g : y 0=sample B xs n b)
    (q : Stream y (point B xs n) (count B xs n)) :
    let z := y (11*count B xs n)
    (Prefix.alarm.eventually z ↔ b=true) ∧ ((∃j,lost z j) ↔ b=true) ∧
    (b=false → Silent z (time xs n+11*count B xs n)) := by
  have r := waiting B xs n b a
  have p : Cable.Ferry.port (tempo B) (count B xs n) (7*u B xs n)=point B xs n :=
    Cable.Ferry.portEq (fits B xs n)
  have h := Cable.Ferry.ready (tempo B) (count B xs n) (7*u B xs n)
  rw [p] at h
  have u := q.transit (h.lower (by rw [g];exact r))
  rw [g] at u
  exact edits B xs n b a u

end Rule30.SparseTag.Tide.Ferry
