import Rule30.DoubleRelayBobbinTrackQuietSpareSelect
import Rule30.DoubleRelayBobbinTrackQuietLeakSpare

/-! The two-ray lower bound is attained. At the configured tick the
input ray differs, its neighbor is common and the last distinction
is exactly at distance two, even for an arbitrary common suffix. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

variable {x : Row} {a : Int} {m : Nat} {b : Bool}

theorem Ready.pair (h : Ready x a m b) (f : x (a+↑(distance m)+1)=false)
    (s : Nat) (l : s≤2*m) :
    (front x a m (s+1) 2 || front x a m (s+1) 3)=decide (s%2=0) := by
  induction s with
  | zero =>
    have w : front x a m 0 1=false := by simpa [front,run] using f
    rw [time,time,show (2:Int)-2=0 by decide,show (2:Int)-1=1 by decide,
      show (3:Int)-2=1 by decide,show (3:Int)-1=2 by decide,h.first 0 (by omega),w]
    cases front x a m 0 2 <;> simp [localRule]
  | succ s ih =>
    rw [time m (s+1) 2,time m (s+1) 3,show (2:Int)-2=0 by decide,show (2:Int)-1=1 by decide,
      show (3:Int)-2=1 by decide,show (3:Int)-1=2 by decide,h.first _ (by omega),
      h.second _ (by omega),localRule,localRule,ih (by omega)]
    by_cases g : s%2=0 <;> simp [g] <;> omega

theorem Ready.neighbor_end (h : Ready x a m b) (f : x (a+↑(distance m)+1)=false) :
    atRay x a (duration m) 1=false := by
  have e (i : Int) : atRay x a (2*m+1) (i+4)=front x a m (2*m+1) i := by
    rw [atRay,front]
    congr 1
    unfold distance
    omega
  have u : atRay x a (2*m+2) 5=false := by
    rw [next (2*m+1),show (5:Int)=1+4 by decide,
      show (1:Int)+4+1=2+4 by decide,show (1:Int)+4+2=3+4 by decide,e,e,e,
      h.second _ (by omega),localRule,h.pair f _ (by omega),decide_eq_true (by omega)]
    rfl
  have v : atRay x a (2*m+3) 3=true := by
    rw [next (2*m+2),show (3:Int)+1=4 by decide,show (3:Int)+2=5 by decide,
      h.meet.2.2.2.1,h.meet.2.2.2.2,u]
    rfl
  rw [duration,next (2*m+3),show (1:Int)+2=3 by decide,h.last.2.1,v]
  simp [localRule]

variable (m n : Nat) (b u v w : Bool) (z : Row)

theorem data : device m n b u v w z (entry m n+2)=b := by
  rw [device,mount,if_neg (by omega)]
  exact (valid m n b u v w z).data

theorem edge (s : Nat) :
    Rightmost (run (device m n false u v w z) s) (run (device m n true u v w z) s)
      (entry m n+↑s+2) := by
  have r : Rightmost (device m n false u v w z) (device m n true u v w z) (entry m n+2) :=
    ⟨by rw [data,data];decide,fun i h =>
       choice m n false u v w z true u v w i (Or.inl (by omega))
        (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)⟩
  rw [show entry m n+↑s+2=entry m n+2+↑s by omega]
  exact r.after s

theorem delivery :
    run (device m n b true false w z) (duration m) (port m n)= !b ∧
    run (device m n b true false w z) (duration m) (port m n+1)=false := by
  obtain ⟨u,v,_⟩ := values m n b true false w z
  have h := (valid m n b true false w z).prepare u
  have d := h.read
  have g := h.neighbor_end v
  rw [atRay,show entry m n+↑(duration m)+0=port m n by unfold entry port Solo.Gate.entry;omega] at d
  rw [atRay,show entry m n+↑(duration m)+1=port m n+1 by unfold entry port Solo.Gate.entry;omega] at g
  unfold device
  rw [east _ _ _ _ _ (by unfold entry port Solo.Gate.entry;omega),
     east _ _ _ _ _ (by unfold entry port Solo.Gate.entry;omega)]
  exact ⟨d,g⟩

theorem sharp :
    let x := device m n false true false w z
    let y := device m n true true false w z
    x (entry m n)=y (entry m n) ∧
    run x (duration m) (port m n)≠run y (duration m) (port m n) ∧
    run x (duration m) (port m n+1)=run y (duration m) (port m n+1) ∧
    ∀s : Nat,Rightmost (run x s) (run y s) (entry m n+↑s+2) := by
  exact ⟨choice m n false true false w z true true false w _ (Or.inl (by omega))
    (Or.inr rfl) (Or.inr rfl) (Or.inr rfl),
    by rw [(delivery m n false w z).1,(delivery m n true w z).1]; decide,
    (delivery m n false w z).2.trans (delivery m n true w z).2.symm,edge m n true false w z⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
