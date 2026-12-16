import Rule30.DoubleRelayBobbinTrackQuietSpareSharp

/-! The entire pair of installed rows differs in precisely one
cell on each even tick up to and including two ticks before release.
A local change there switches the full subsequent trajectory. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

variable {x : Row} {a : Int} {m : Nat} {b : Bool}

theorem Slot.even (h : Slot x a m b) (i : Nat) (l : i≤m+1) :
    atRay x a (2*i) 0=true ∧ atRay x a (2*i) 1=false ∧
      atRay x a (2*i) 2=(b ^^ (decide (i=m+1) && x (a+↑(distance m)))) := by
  by_cases k : i=m+1
  · rw [k,show 2*(m+1)=2*m+2 by omega,decide_eq_true rfl,Bool.true_and]
    cases u : x (a+↑(distance m))
    · simpa [phase] using h.memory (2*m+2) (Or.inr ⟨Nat.le_refl _,u⟩)
    have f := (h.prepare u).meet
    simpa using And.intro f.1 (And.intro f.2.1 f.2.2.1)
  simpa [phase,k] using h.memory (2*i) (Or.inl (by omega))

variable (m n : Nat) (b u v w : Bool) (z : Row)

theorem prior (s : Nat) (l : s≤duration m+136) :
    Welcome.line (device m n b u v w z) s=Welcome.field s 73 := by
  rw [device,(valid m n b u v w z).shield.same]
  exact Welcome.before _ _ _ _ l

theorem spare_bit (i : Nat) (l : i≤m+1) :
    run (device m n b u v w z) (2*i) (entry m n+↑(2*i:Nat)+2)=
      (b ^^ (decide (i=m+1) && u)) := by
  rw [device,east _ _ _ _ _ (by omega)]
  have e := (valid m n b u v w z).even i l
  have g := (values m n b u v w z).1
  unfold place at g
  rw [g] at e
  exact e.2.2

theorem left (i : Nat) (l : i≤m+1) (j : Int) (p : j<entry m n+↑(2*i:Nat)+2) :
    run (device m n b u v w z) (2*i) j=run (plate m n) (2*i) j := by
  let r := j-(entry m n+↑(2*i:Nat))
  have e : j=entry m n+↑(2*i:Nat)+r := by unfold r;omega
  rw [e]
  by_cases d : r<0
  · exact (valid m n b u v w z).shield.west (2*i) (by unfold duration;omega) r d
  rw [device,east _ _ _ _ _ (by omega)]
  have f := (valid m n b u v w z).even i l
  have h := pin m n (2*i) r (by omega)
  change atRay _ _ _ r=atRay _ _ _ r
  rw [h]
  rcases (show r=0 ∨ r=1 by omega) with t|t
  · rw [t,decide_eq_true rfl,f.1]
  rw [t,decide_eq_false (by decide),f.2.1]

theorem matched (i : Nat) (l : i≤m+1) :
    run (device m n (!b) u v w z) (2*i)=
      Beam.veto (device m n b u v w z) (2*i) (entry m n+↑(2*i:Nat)+2) := by
  funext j
  rw [Beam.veto]
  split
  next g =>
    rw [g,spare_bit _ _ _ _ _ _ _ _ l,spare_bit _ _ _ _ _ _ _ _ l]
    cases b <;> cases (decide (i=m+1) && u) <;> decide
  next g =>
    by_cases d : j<entry m n+↑(2*i:Nat)+2
    · rw [left _ _ _ _ _ _ _ _ l j d,left _ _ _ _ _ _ _ _ l j d]
    have a := (edge m n u v w z (2*i)).2 j (by omega)
    cases b
    · exact a.symm
    exact a

def edit (i s : Nat) :=
  if s<2*i then run (device m n b u v w z) s
  else run (Beam.veto (device m n b u v w z) (2*i) (entry m n+↑(2*i:Nat)+2)) (s-2*i)

theorem column (i : Nat) (l : i≤m+1) :
    (fun s => edit m n b u v w z i s 73)=Welcome.line (device m n (!b) u v w z) := by
  funext s
  rw [edit]
  split
  next h =>
    have d : s≤duration m+136 := by unfold duration;omega
    exact (prior m n b u v w z s d).trans (prior m n (!b) u v w z s d).symm
  next h =>
    rw [←matched _ _ _ _ _ _ _ _ l,←run_add,Nat.add_sub_of_le (by omega)]
    rfl

theorem after_edit (i : Nat) (l : i≤m+1) :
    (∃s,Welcome.five (fun t => edit m n b u v w z i t 73) s) ↔ vote (!b) u v w=true := by
  rw [column _ _ _ _ _ _ _ _ l]
  exact (station m n (!b) u v w z).1

theorem toggles (i : Nat) (l : i≤m+1) :
    (∃s,Welcome.five (fun t => edit m n b u true w z i t 73) s) ↔
      ¬Welcome.seen (device m n b u true w z) := by
  rw [after_edit _ _ _ _ _ _ _ _ l,(equal m n b u w z).1]
  cases b <;> cases u <;> cases w <;> decide

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
