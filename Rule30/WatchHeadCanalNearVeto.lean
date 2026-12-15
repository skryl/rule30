import Rule30.WatchHeadCanalNearResult

/-! Restore the oscillator through a single intervention on an
actual generated contact. The same statement works at any later
position along the cable through the key. -/
namespace Rule30.SparseTag.Tide.Near
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost breaks pulse)
open Cable.Oscillator (count calibrated)
open Two.Feedback.Five.Watch
set_option maxRecDepth 4500
open Beat (tempo)
open Tower.Sentry.Canal (Fork.cut)
open Tower.Sentry renaming flip → invertCell

variable {x : Row} {t T : Nat}

theorem altered (a : Window.Blank x) (l : t≤T)
    (h : Cable.Oscillator.Fresh T x t) (p : 4∣T)
    (e : (x (Cable.Oscillator.nose T t) ^^ Carrier.ray Cable.cold t 1)=false) :
    ∀ j,run (slide T x) j 2=pulse (t+j) := by
  have g : Cable.Oscillator.Fresh T (run x 0) t := by rw [run];exact h
  obtain ⟨w,v⟩ := Cable.Oscillator.transfer l p g (Tower.Sentry.Canal.Sluice.ordinary _ _ _)
  have b : Window.Blank (slide T x) := by
    obtain ⟨m,r⟩ := a
    exact ⟨m-↑(saved T),fun i hi => r _ (by omega)⟩
  have q := Window.beatLate b (Nat.sub_le T t) (gateShift w)
  have z : run (slide T x) (T-t) (Window.pin T)=false := by
    rw [moves,slide,sensor,v,run,e]
  intro j
  rw [q.quiet z,Column.Heartbeat.pattern,show T-(T-t)+j+7*0=t+j by omega]

theorem atContact (x : Row) (t T : Nat) (i : Int) :
    invertCell (run (slide T x) t) (i-↑(saved T))=
      slide T (invertCell (run x t) i) := by
  funext j
  simp only [moves,invertCell,Tower.trial,slide]
  by_cases h : j=i-↑(saved T)
  · rw [if_pos h,if_pos (by omega),Int.sub_add_cancel]
  rw [if_neg h,if_neg (by omega)]

theorem blankFlip (a : Window.Blank x) (i : Int) : Window.Blank (invertCell x i) := by
  obtain ⟨m,f⟩ := a
  refine ⟨max m (i+1),fun j h => ?_⟩
  rw [invertCell,Tower.trial,if_neg (by omega),f _ (by omega)]

variable (B : Nat) (xs : Bits) (n : Nat) (a : size xs.length n≤B)
include a

theorem undo (s : Nat) (e : time xs n≤s) (h : s≤tempo B) (j : Nat) :
    run (slide (tempo B) (Beat.interrupt B xs n true s)) j 2=pulse (s+j) := by
  have p : Window.Blank (Beat.start B xs n true) := ⟨_,Beat.blank B xs n true a⟩
  apply altered (blankFlip (p.run s) _) h (Beat.edited B xs n true a s e)
    (Beat.aligned B) _ j
  have k := Beat.journey B xs n true s e h
  unfold Beat.interrupt Beat.cell at *
  rw [invertCell,Tower.trial,if_pos rfl]
  exact (show ∀x y : Bool,(x ^^ y)=true → ((!x) ^^ y)=false by decide) _ _ k

theorem veto (j : Nat) :
    let q := clock B xs n true a
    let y := Tower.Sentry.Canal.Fork.cut q (address xs.length n+1) (time xs n)
    run y j 2=pulse (time xs n+j) := by
  let d := address xs.length n+1
  let t := time xs n
  let T := tempo B
  have k : (clock B xs n true a).tap d+↑t=Beat.port B xs n-↑(saved T) := by
    rw [clock,taps,←Beat.location B xs n true a]
    unfold d T t
    omega
  dsimp only
  rw [Tower.Sentry.Canal.Fork.cut,k,actual,start,atContact]
  exact undo B xs n a _ (Nat.le_refl _) (by have := Beat.clearance B xs n a;omega) j

end Rule30.SparseTag.Tide.Near
