import Rule30.CompassBellCrestTempoFieldCarryChimeLeast

/-! One physical bit changes the branch forever, on a common
western half-line. Across the whole column it changes exactly
three dates in every turn. The later clock remains periodic. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

open Rule30.HiddenTile
open Recur.Tag (reports)

def switched (w : Word) (s : Bool) := Recur.initial (menu w) s
def sensor (w : Word) (s : Bool) (t : Nat) := run (switched w s) t Oak.station

theorem sameSeed (w : Word) (s : Bool) (i : Int) (g : i≠0) :
    switched w s i=seed w i := by
  simp [switched,seed,Recur.initial,Two.Feedback.Five.Guarded.seed,g]

theorem turned (w : Word) (s : Bool) (i : Nat) :
    Recur.state (menu w) s i=(current w i^^s) := by
  induction i with
  | zero => cases s <;> rfl
  | succ i ih =>
    rw [Recur.state,ih]
    change Recur.result (current w i^^s) (menu w i)=(Recur.result (current w i) (menu w i)^^s)
    cases current w i <;> cases menu w i <;> cases s <;> rfl

theorem three (w : Word) (s : Bool) (k i : Nat) (l : i<period) :
    sensor w s (period*k+i)≠sensor w false (period*k+i) ↔ Recur.gap i ∧ s=true := by
  have g := (activated (menu w) s).1.live k
  have q := (activated (menu w) false).1.live k
  have v := Recur.compare g.1.covered q.1.covered l
  rw [g.2,q.2,(activated (menu w) s).2,(activated (menu w) false).2,turned,turned _ false] at v
  rw [sensor,sensor,run_add,run_add (switched w false)]
  exact v.trans (and_congr_right fun _ => by cases current w k <;> cases s <;> decide)

theorem changes (w : Word) (s : Bool) (t : Nat) :
    sensor w s t≠sensor w false t ↔ Recur.gap (t%period) ∧ s=true := by
  have h := three w s (t/period) (t%period) (by unfold period;omega)
  rwa [show period*(t/period)+t%period=t by unfold period;omega] at h

theorem clock (w : Word) (s : Bool) (t : Nat) (h : period*w.length≤t) :
    sensor w s (t+447663)=sensor w s t := by
  have u := changes w s t
  have v := changes w s (t+447663)
  have e : sensor w false (t+447663)=sensor w false t := by
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_assoc]
    exact oscillates w q
  rw [e,show (t+447663)%period=t%period by unfold period;omega,←u] at v
  clear u e
  generalize sensor w s (t+447663)=a at v ⊢
  generalize sensor w s t=b at v ⊢
  generalize sensor w false t=c at v
  cases a <;> cases b <;> cases c <;> simp_all

theorem markTurn (w : Word) (s : Bool) (k : Nat) :
    mark (switched w s) k=((current w k^^s)&&menu w k) := by
  rw [switched,(activated _ _).1.request,(activated _ _).2,turned]

theorem asPair (w : Word) (s : Bool) (t : Nat) :
    reports (switched w s) t ↔ ∃i,t=finish (i+1) ∧
      (current w (i+1)^^s)=true ∧ menu w (i+1)=true := by
  have g : Loaded (menu w) 0 (switched w s) := (activated _ _).1
  simp only [reports,g.report,markTurn,Bool.and_eq_true]
  constructor
  · rintro ⟨u,⟨i,rfl,p⟩,rfl⟩
    exact ⟨i,by unfold finish Recur.anchor period;omega,p⟩
  rintro ⟨i,rfl,p⟩
  exact ⟨_,⟨i,rfl,p⟩,by unfold finish Recur.anchor period;omega⟩

theorem branchReports (w : Word) (s : Bool) (t : Nat) (g : finish 1≤t) (h : finish w.length≤t) :
    reports (switched w s) t ↔ (root w^^s)=true ∧ ∃n,t=finish w.length+447663*n := by
  rw [asPair]
  constructor
  · rintro ⟨i,rfl,p,q⟩
    have e := lane w (i+1) q
    let n := (i+1-w.length)/3
    have d : i+1=visit w n := by unfold finish period at h;unfold n visit;omega
    rw [d,(returns w n).1] at p
    exact ⟨p,n,by rw [d];unfold finish visit period;omega⟩
  rintro ⟨p,n,rfl⟩
  let i := visit w n-1
  have e : i+1=visit w n := by unfold i visit;unfold finish period at g;omega
  exact ⟨i,by rw [e];unfold finish visit period;omega,
    by rw [e,(returns w n).1];exact p,by rw [e];exact (letters w n).1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
