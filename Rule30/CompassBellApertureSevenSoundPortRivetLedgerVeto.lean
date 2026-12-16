import Rule30.CompassBellApertureSevenSoundPortRivetLedgerEdit

/-! The data tap itself has a causal test at any position.
Any single reached one vetoes a report with one unit of surplus.
Earlier prefix counts determine the actual time of the edit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger
open Rule30.HiddenTile Rule30.HiddenTile.Pace
open Ruler (frame)
open Piece

variable {k : Nat} {u v : Data}

theorem subtract (n : Nat) (l : k<(u++true::v).count true) (q : u.count true≤k) :
    let w:=u++true::v
    let p:=site (launch n w.length k) u
    Pin.Verdict (Pin.change (seed n k w) p (time u)) (due w.length k) n
      (decide (k+1<w.count true)) := by
  let w:=u++true::v
  let T:=due w.length k
  let s:=time u
  let t:=T-s
  let p:=site (launch n w.length k) u
  have len : w.length=u.length+(v.length+1) := by simp [w]
  have num : w.count true=u.count true+(v.count true+1) := by simp [w,List.count_cons]
  change k<w.count true at l
  have e : s+t=T := by unfold t T s time due;omega
  have late : s+t=77+714*w.length+17*k := e
  have rest : 12+Pace.ticks (long::Pace.path v)+9=108+714*v.length+17*v.count true := by
    rw [Pace.ticks,Pace.duration,show Pace.cost long=87 by decide];omega
  have q1 : t≤12+Pace.ticks (long::Pace.path v)+9 := by unfold s time at late;omega
  have q2 : decide (t<12+Pace.ticks (long::Pace.path v)+9)=decide (k+1<w.count true) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    unfold s time at late;omega
  have pos : p-21-↑(Pace.width (long::Pace.path v))=Pin.site (s+t) n-↑t := by
    rw [Pace.width,Pace.length,show span long=102 from rfl,e]
    unfold p site launch origin
    change _=Pin.site (due w.length k) n-↑t
    unfold T s at e
    omega
  have g : (39+Pace.offset (long::Pace.path v))%17=s%17 := by
    rw [Pace.offset,show Pace.phase long=15 by decide]
    unfold s time;have := phase v;omega
  have m : (s+t)%17=9 := by rw [e];unfold T due;omega
  have b : Pin.Prepared (seed n k w) (s+t) n := by rw [e];exact prepared n (by omega)
  have r (a : Nat) (z : a<t) :
      Edge (frame (seed n k w) (s+a)) (Pin.site (s+t) n-↑(s+t:Nat)) (s+a) := by
    rw [e]
    have d : s+a<T := by omega
    exact edge n k w _ (by unfold T due at d;unfold due;omega)
  have h : At (run (seed n k w) s) (p-21) (long::Pace.path v) :=
    actual (u:=u) (v:=v) (installed n k w)
  have a := changed h pos g q1 m b r
  rw [show p-21+21=p by omega,e,q2] at a
  exact a

theorem veto (n : Nat) (l : (u++true::v).count true=k+1) :
    let w:=u++true::v
    let p:=site (launch n w.length k) u
    let x:=seed n k w
    run x (time u) p=true ∧
    Pin.Ring (run x) (due w.length k) n ∧
    Pin.Rest (Pin.change x p (time u)) := by
  have a := verdict (k:=k) (w:=u++true::v) n (by omega)
  have b := subtract (k:=k) (u:=u) (v:=v) n (by omega) (by
    simp [List.count_cons] at l;omega)
  dsimp only at b
  rw [decide_eq_true (by omega)] at a
  rw [decide_eq_false (by omega)] at b
  exact ⟨symbol n k u v true,a,b⟩

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
