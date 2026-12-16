import Rule30.CompassQueueFlareReelLatchPair

/-! Two independently unbounded waits. All ordinary rounds regenerate the actual pair, each controlled round clears a high instead, and the first empty contact and first completed vertical 00 coincide. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Latch

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}

/-- Wait m whole pairs in the two-pair state. Clear the head, then wait k whole
pairs in the one-pair state and clear the head again. -/
def path (f : Nat → Row) (d m k : Nat) := twice f (d+2*m) k
def rounds (m k : Nat) := m+k+2

theorem Pool.schedule (h : Pool f) (d m k : Nat) (l : i<rounds m k) :
    Round (path f d m k) (start d+22*i) (if i≤m then 1 else 0)
      (decide (i≠m ∧ i+1≠rounds m k)) := by
  unfold rounds at l ⊢
  rcases Nat.lt_trichotomy i m with a|a|a
  · rw [if_pos (by omega),decide_eq_true (by omega),
      show start d+22*i=start (d+2*i) by unfold start;omega]
    apply (h.two _).copy
    intro t u
    rw [path,twice,before _ (by unfold late lowAt start at *;omega),
      once,before _ (by unfold early start at *;omega)]
  · subst i
    rw [if_pos (by omega),decide_eq_false (by omega),
      show start d+22*m=start (d+2*m) by unfold start;omega]
    apply (h.first_clear _).copy
    intro t u
    rw [path,twice,before _ (by unfold late lowAt;omega)]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=m+j+1 := ⟨i-m-1,by omega⟩
  rw [if_neg (by omega),show start d+22*(m+j+1)=lowAt (d+2*m) j by unfold lowAt start;omega]
  by_cases e : j=k
  · subst j
    rw [decide_eq_false (by omega)]
    exact h.second_clear _ _
  rw [decide_eq_true (by omega)]
  apply (h.one _ _).copy
  intro t u
  rw [path,twice,before _ (by unfold late lowAt at *;omega)]

theorem end_at (d m k : Nat) : start d+22*rounds m k=lowAt (d+2*m) (k+1) := by
  unfold start rounds lowAt;unfold start;omega

theorem Pool.exhausted (h : Pool f) (d m k : Nat) :
    First (fun j => CTS.halted (inspect (path f d m k) (start d) j)) (2*rounds m k) := by
  constructor
  · dsimp only
    rw [inspect,if_pos (by omega),show 2*rounds m k/2=rounds m k by omega,
      path,end_at,h.empty]
    rfl
  intro j l
  have e := (h.schedule d m k (i:=j/2) (by omega)).nonempty
  dsimp only
  rw [inspect]
  split
  · exact e.1
  exact e.2

theorem Pool.result (h : Pool f) (d m k : Nat) :
    let y := path f d m k
    let z := start d+22*rounds m k
    Quiet (beat f) ∧ Quiet (beat (once f (d+2*m))) ∧
    First (fun j => CTS.halted (inspect y (start d) j)) (2*rounds m k) ∧
    First (double (beat y)) z ∧ First (fun t => Full.detector.fires (y t)) (z-1) := by
  dsimp only
  rw [end_at]
  exact ⟨h.wait,h.one_quiet _,h.exhausted _ _ _,(h.hit _ _).first,h.spatial _ _⟩

theorem changed (f : Nat → Row) (d m k : Nat) :
    let a := early (d+2*m)
    let b := late (d+2*m) k
    let y := path f d m k
    (∀i,i<a → y i=f i) ∧ y a=Copy.flip (f a) 9 ∧
    (∀i,a≤i → i+1≠b → y (i+1)=Rule30.step (y i)) ∧
    y b=Copy.flip (Rule30.step (y (b-1))) 9 := by
  dsimp only
  have z : early (d+2*m)<late (d+2*m) k := by unfold early late lowAt;omega
  unfold path twice
  refine ⟨fun i l => ?_,?_,fun i l e => ?_,?_⟩
  · rw [before _ (by omega),once,before _ l]
  · rw [before _ z,once,edit]
  · by_cases a : late (d+2*m) k≤i
    · exact onward _ a
    rw [before _ (by omega),before _ (by omega)]
    exact onward _ l
  have p := onward f (s:=early (d+2*m)) (t:=late (d+2*m) k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at p
  rw [edit,before _ (by omega),once,p]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Latch
