import Rule30.WatchBankFlip
import Rule30.WatchBankTrack

/-!
On the period-seven template the two diagnostic futures disagree
at the same physical site on every later cycle. With the finite
controller, the same difference can also decide the future exit.
-/
namespace Rule30.Watched.Control.Store.Banks.Patch

private def rail (t : Nat) : Rail := fun i => Watched.wall t (-↑i)

private theorem asBuild (t x : Nat) : state t x=build (rail t) x := by
  funext i
  by_cases h : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [Watched.left _ _ (by omega),Control.left]
    rfl
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [Watched.right,Control.right]

variable {w : Nat}

private theorem modified_row (h : Tagged (w <<< 1) true false) :
    ∃ z, Tagged (z <<< 1) true true ∧ run (flip (run (row w) 1) 8) 7=row z := by
  let y := high 3 (altered (w <<< 1))
  have a : run (flip (run (row w) 1) 8) 3=state 0 y := by
    rw [show run (row w) 1=step (row w) by rfl,row,Watched.one _ _ (fun _ => h.signals.1),
      asBuild,flip_raw,←asBuild,run,run,run,run,
      Watched.one _ _ (by intro h;omega),Watched.one _ _ (by intro h;omega),
      Watched.one _ _ (by intro h;omega)]
    rfl
  obtain ⟨i,j⟩ := modified h
  have e : state 0 y=row (y >>> 1) := by rw [row,low i]
  refine ⟨act 3 y >>> 1,?_,?_⟩
  · rw [low j.signals.1]
    exact j
  rw [show 7=3+4 by decide,run_add,a,e,Watched.output,row,low j.signals.1,
    pass,low i]
  rfl

theorem retained {m q : Bool} (h : Tagged (w <<< 1) m q) (n : Nat) :
    showLanes (run (row w) (8*n+1)) m (!q) := by
  induction n generalizing w with
  | zero =>
    obtain ⟨i,_,u,v,e⟩ := h.signals
    rw [show 8*0+1=1 by decide,row,run,run,Watched.one _ _ (fun _ => i)]
    exact ⟨(Watched.right 1 _ 6).trans u,(Watched.right 1 _ 2).trans v,
      (Watched.right 1 _ 7).trans e⟩
  | succ n ih =>
    obtain ⟨u,k⟩ := tick_pair h
    obtain ⟨v,t⟩ := tick_pair k
    rw [Bool.not_not] at t
    rw [show 8*(n+1)+1=4+(4+(8*n+1)) by omega,run_add,reset _ u,run_add,reset _ v]
    exact ih t

theorem reverse (h : Has w false false) (n j : Nat) :
    let s := run (row w) (41+8*n)
    run s (8*j) 7=true ∧ run s (8*j) 8=true ∧
    run (flip s 8) (8*j) 7=true ∧ run (flip s 8) (8*j) 8=false := by
  obtain ⟨l,t⟩ := sustain h n
  obtain ⟨u,v⟩ := (cycle h (n+j)).2.1
  dsimp only
  rw [←run_add,show 41+8*n+8*j=41+8*(n+j) by omega]
  refine ⟨u,v.2,?_⟩
  cases j with
  | zero =>
    have b := (cycle h n).2.1
    rw [show 8*0=0 by decide,run,flip,flip]
    simp [b.1,b.2.2]
  | succ j =>
    obtain ⟨z,p,k⟩ := modified_row t
    rw [show 41+8*n=4*(10+2*n)+1 by omega,run_add,orbit l,
      show 8*(j+1)=7+(8*j+1) by omega,run_add,k]
    exact ⟨(retained p j).1,(retained p j).2.2⟩

theorem decision_changes (h : Has w false false) (n : Nat) :
    let cs := train [.clear] probe
    let s := input (program (n+1) cs) w
    ¬ alarm.eventually s ∧ First (flip (run s 41) 8) (7+8*n+26) := by
  let cs := train [.clear] probe
  have t := run_ops h (n+1) [.clear]
  obtain ⟨u,v⟩ := acquired h
  let ps := waitFor n cs
  have a : waitFor (n+1) cs=3::3::ps := by
    rw [waitFor,show 2*(n+1)=2*n+1+1 by omega,hold_succ,hold_succ];rfl
  obtain ⟨p,j⟩ := perturb v ps
  have e := j.completes (exit_now p n cs)
  rw [←Nat.add_assoc] at e
  dsimp only
  refine ⟨t,?_⟩
  rw [show 41=4*10+1 by decide,run_add,program,(loop _ u).eq,a]
  exact e

end Rule30.Watched.Control.Store.Banks.Patch
