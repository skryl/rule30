import Rule30.TrackLyricFar
import Rule30.TrackLyricWatchGuard

/-! For any fixed startup delay, unconditional one-cell observation.
The finite initial address table depends only on the chosen delay.
After restart the common periodic table takes over. -/
namespace Rule30.TrackLyric.WatchDelay
open Penta.Toll.East.StrikeGrid.Fifo
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1100

def source (m : Nat) := (Guard.install m).row []
def index (m t : Nat) :=
  ((List.range (2*Guard.elapsed m+1048577)).find? fun r : Nat =>
    !(run (source m) t (-1-t-r))).getD 0

def initial (m : Nat) : Vector Int (Guard.elapsed m) :=
  Vector.ofFn fun d => -1-d.val-index m d.val

def site (m t : Nat) : Int :=
  if e : t<Guard.elapsed m then (initial m)[t]'e else Watch.atTick (t-Guard.elapsed m)

theorem west (m : Nat) (j : Int) (l : j<0) :
    run (source m) (Guard.elapsed m) j=Watch.stock j := by
  rw [source,Guard.restart]
  exact Watch.common _ 0 _ l

theorem found (m t : Nat) (l : t<Guard.elapsed m) :
    index m t<2*Guard.elapsed m+1048577 ∧ run (source m) t (-1-t-index m t)=false := by
  unfold index
  obtain ⟨r,e,f⟩ := Far.before l (west m)
  let p := fun r : Nat => !(run (source m) t (-1-t-r))
  have h : ((List.range (2*Guard.elapsed m+1048577)).find? p).isSome :=
    List.find?_isSome.mpr ⟨r,List.mem_range.mpr e,by simp [p,f]⟩
  obtain ⟨j,z⟩ := Option.isSome_iff_exists.mp h
  have a := List.find?_some z
  rw [z]
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some z),by simpa [p] using a⟩

theorem quiet (m : Nat) (u : Word) (t : Nat) (l : t<Guard.elapsed m) :
    run ((Guard.install m).row u) t (site m t)=false := by
  simp only [site,dif_pos l,initial,Vector.getElem_ofFn]
  refine Eq.trans ?_ (found m t l).2
  apply light_cone
  intro j _ h
  have a := Admission.seed (Guard.repeats m) u
  have b := Admission.seed (Guard.repeats m) []
  exact (a.base j (by omega)).trans (b.base j (by omega)).symm

theorem delayed (m : Nat) (u : Word) (t : Nat) :
    run ((Guard.install m).row u) t (site m t)=true ↔
      ∃s,t=Guard.elapsed m+s ∧ run (Drain.install.row (Guard.residual m u)) s (Watch.atTick s)=true := by
  constructor
  · intro h
    by_cases e : t<Guard.elapsed m
    · exact False.elim (Bool.false_ne_true ((quiet m u t e).symm.trans h))
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    rw [site,dif_neg e,Nat.add_sub_cancel_left,run_add,Guard.restart] at h
    exact ⟨s,rfl,h⟩
  rintro ⟨s,rfl,h⟩
  rw [site,dif_neg (by omega),Nat.add_sub_cancel_left,run_add,Guard.restart]
  exact h

theorem late (m : Nat) (u : Word) (cut : Nat) :
    (∃t,cut≤t ∧ run ((Guard.install m).row u) t (site m t)=true) ↔
      ∃k,queue (Drain.install.row (Guard.residual m u)) k=[] := by
  constructor
  · rintro ⟨t,_,z⟩
    obtain ⟨s,_,p⟩ := (delayed m u t).mp z
    exact (Watch.late _ 0).mp ⟨s,Nat.zero_le _,p⟩
  intro q
  obtain ⟨s,l,z⟩ := (Watch.late _ cut).mpr q
  exact ⟨Guard.elapsed m+s,by omega,(delayed m u _).mpr ⟨s,rfl,z⟩⟩

theorem same {a : WatchGuard.Table} (h : WatchGuard.Certified a)
    (m : Nat) (u : Word) (t : Nat) :
    run ((Guard.install m).row u) t (site m t)=true ↔
      run ((Guard.install m).row u) t (WatchGuard.site a t)=true :=
  (delayed m u t).trans (WatchGuard.delayed h m u t).symm

theorem cm2 (m : Nat) (p : Two.CM.Table) (s : Two.CM.State)
    (aux : Word → Word)
    (r : Bridge.Delivery DoubleRelay.Bobbin.Track.Latch.Fixed.program (Sender.input p s)
      (run ((Guard.mounted m aux).row (Sender.input p s)) (Guard.elapsed m))) (cut : Nat) :
    (∃t,cut≤t ∧ run ((Guard.mounted m aux).row (Sender.input p s)) t (site m t)=true) ↔
      Two.CM.Terminates p s := by
  have e := DoubleRelay.Bobbin.Track.Latch.Fixed.correct (Two.CM.program p) (Two.CM.start p s)
  rw [Guard.mounted,Release.mountRow] at r ⊢
  rw [Guard.restart] at r
  exact (late m _ cut).trans ((Bridge.empty e r).trans
    ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackLyric.WatchDelay
