import Rule30.DoubleRelayBobbinTrackSoloFenceKnockOverlap

/-! Any repeated western tape large enough to meet a long pilot would prevent all later departures. Knock must therefore break each candidate period in a finite interval. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Lock
open HiddenTile.Fir (view_run)

variable {x : Row} {s : Job} {m p N : Nat} {w : Stage s}

def Repeats (x : Row) (m N p : Nat) :=
  Band (HiddenTile.Fir.view x 11) m N p

theorem reference (w : Stage s) :
    Pilot (HiddenTile.Fir.view (run w.pilot w.beginAt) 11) := by
  intro t
  rw [view_run,HiddenTile.Fir.view,Int.add_zero,←run_add,w.plays]

def Starts (w : Stage s) (x : Row) :=
  ∀t,w.beginAt≤t → t<w.depth → run x t 11=flash (t-w.beginAt)

theorem Starts.pin (a : Starts w x) (l : m+p≤w.beginAt+119)
    (z : 0<p) (e : Repeats x m N p) (t : Nat) (h : w.beginAt≤t) (r : t<N) :
    run x t 11=flash (t-w.beginAt) := by
  have g := Pulse.depth w
  have b : ∀u<m+w.beginAt+p+155,
      run (HiddenTile.Fir.view x 11) (w.beginAt+u) 0=flash u := by
    intro u q
    rw [view_run,HiddenTile.Fir.view,Int.add_zero,a _ (by omega) (by omega),
      Nat.add_sub_cancel_left]
  have f := Band.frozen e z (reference w) w.beginAt b (t-w.beginAt) (by omega)
  rwa [view_run,HiddenTile.Fir.view,Int.add_zero,Nat.add_sub_of_le h] at f

theorem broken (h : ¬Repeats x m N p) :
    ∃d,m≤d ∧ d<N ∧ x (11-↑d)≠x (11-↑(d+p:Nat)) := by
  apply Classical.byContradiction
  intro g
  apply h
  intro d l r
  rw [HiddenTile.Fir.view,HiddenTile.Fir.view,←Int.sub_eq_add_neg,←Int.sub_eq_add_neg]
  exact Classical.byContradiction fun e => g ⟨_,l,r,e⟩

theorem Starts.pair (a : Starts w x) (l : m+p≤w.beginAt+119)
    (z : 0<p) (t : Nat) (h : w.beginAt≤t)
    (b : run x t 11=false) (c : run x (t+1) 11=false) :
    ¬Repeats x m (t+2) p := by
  intro e
  rw [a.pin l z e t h (by omega),flash] at b
  rw [a.pin l z e _ (by omega) (by omega),flash] at c
  simp at b c
  omega

theorem finite (s : Job) (n : Nat) (l : m+p≤(stage s n).beginAt+119) (z : 0<p) :
    ∃d,m≤d ∧ d<visit s n ∧ row s (11-↑d)≠row s (11-↑(d+p:Nat)) := by
  have a : Starts (stage s n) (row s) := (window s n).pilot
  have e := reach s n
  have r := (window s n).last (t:=visit s n-5) (by change _=visit s n;omega)
  have g := a.pair l z (visit s n-5+3) (by omega) r.2.2.1 r.2.2.2
  rw [show visit s n-5+3+2=visit s n by omega] at g
  exact broken g

theorem west (s : Job) (m p : Nat) (z : 0<p) :
    ∃d≥m,row s (11-↑d)≠row s (11-↑(d+p:Nat)) := by
  obtain ⟨d,h,_,e⟩ := finite s (m+p) (m:=m) (by have := later s (m+p);omega) z
  exact ⟨d,h,e⟩
end Lock

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
