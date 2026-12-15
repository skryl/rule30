import Rule30.HiddenTileCurtainLoop

/-!
Every passed four-bit comparison followed by another four-bit
comparison produces a real narrow decoy. A later shortfall gives
the first broad report after every preceding decoy. The stream
is supplied. Nothing here computes fresh query words at runtime.
-/
namespace Rule30.HiddenTile.Curtain.Decoy
open Stream (Program atQuery elapsed delay next extent)
open Restart (gap)

def Four (s : Program) := ∀ j, (s j).word.length=4 ∧ (s j).threshold=2

variable {s : Program} {x : Row} {n : Nat}

theorem four (h : Four s) (j : Nat) : Four (atQuery s j) := fun n => h (j+n)
theorem more (h : Four s) : Four (Stream.next s) := fun n => h (n+1)

theorem fixed (h : Four s) : extent s=7475 := by
  rw [extent,(h 0).1];rfl

theorem duration (h : Four s) : Stream.delay s=84665 := by
  rw [Stream.delay,(h 0).1,(h 0).2,fixed (more h)]
  decide

theorem calendar (h : Four s) (n : Nat) : elapsed s n=84665*n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [elapsed,duration h,ih (more h)]
    omega

theorem fires (a : Stream.State s x) (h : Four s) (e : ¬(s 0).reports) :
    Balance.detector.fires (run x 77888) := by
  have r := Stream.prepared a
  have u : (s 0).threshold≤(s 0).word.count true := Nat.le_of_not_lt e
  have b := r.track u
  have c := (Stream.prepared (Stream.advance a e).1).high
  rw [duration h,show (84665:Nat)=50932+33733 by decide,run_add] at c
  rw [(h 0).1,(h 0).2,fixed (more h),show time 2 4=50932 by rfl] at b
  have f := enters b (more h 0).1 c
  rw [←run_add] at f
  exact f

theorem misleading (a : Stream.State s x) (h : Four s)
    (pass : ∀ i, i≤n → ¬(s i).reports) :
    Balance.detector.fires (run x (84665*n+77888)) ∧
      ∀ t, t<84665*(n+1) → ¬detector.fires (run x t) := by
  have b := (Stream.arrived a (n:=n) (fun i e => pass i (by omega))).1
  have c := (Stream.arrived a (n:=n+1) (fun i e => pass i (by omega))).2
  rw [calendar h] at b c
  rw [run_add]
  exact ⟨fires b (four h n) (by rw [atQuery,Nat.add_zero];exact pass _ (by omega)),c⟩

theorem later (a : Stream.State s x) (h : Four s) (pass : ∀ i, i<n → ¬(s i).reports)
    (hit : (s n).reports) :
    (∀ i, i<n → Balance.detector.fires (run x (84665*i+77888))) ∧
    firstAt x (84665*n+49436+1326*(s n).word.count true) := by
  have f := Stream.arrivalTime a pass hit
  rw [calendar h,arrival,(h n).1,show 116*budget 4+1156+7140*4=49436 by decide,
    ←Nat.add_assoc] at f
  exact ⟨fun i u => (misleading a h (n:=i) (fun j w => pass _ (by omega))).1,f⟩

end Rule30.HiddenTile.Curtain.Decoy
