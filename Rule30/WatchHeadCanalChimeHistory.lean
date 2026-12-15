import Rule30.WatchHeadCanalChimeWords
import Rule30.WatchHeadCanalChimeControls

/-! A single diagnostic assignment while the oscillator runs.
Silence includes the prefix, the intervention, all comparisons
across it, and the entire infinite future. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime
open Watched.Control.Seven.Edge
open Sound

def splice (x : Row) (k : Nat) (y : Row) (t : Nat) :=
  if t<k then run x t else run y (t-k)
def history (n : Nat) (w : Input) := splice (board n true) 170 (trialRow n w)
def delayed (n : Nat) (i : Int) :=
  splice (board n true) 182 (flip (run (board n true) 182) (site n+i))

variable (n : Nat) (w : Input)

theorem ordinaryRoute : history n key=run (board n true) := by
  funext t
  rw [history,splice,natural]
  split
  · rfl
  rename_i h
  rw [←run_add,Nat.add_sub_cancel' (by omega : 170≤t)]

theorem common (t : Nat) (l : t<170) : history n w t=run (board n true) t :=
  if_pos l

theorem assigned : pins n (history n w 170)=w := literal n w

theorem steady {k : Nat} {x y : Row}
    (a : trace x (site n) 0 k) (l : Lower y (site n) k) (q : Off y (site n))
    (t : Nat) : Lower (splice x k y t) 0 (t+n) := by
  have f (i : Nat) : Lower (run y i) (site n) (k+i) := by
    induction i with
    | zero => exact l
    | succ i ih => exact ih.next (by simpa using q 0 i)
  have u : Lower (splice x k y t) (site n) t := by
    rw [splice]
    split
    · rename_i h
      simpa using (a.1 t h).1
    rename_i h
    simpa only [Nat.add_sub_cancel' (by omega : k≤t)] using f (t-k)
  simpa only [site,Int.sub_self] using Fork.westward u n

theorem intact (h : w≠key) (t : Nat) : face (history n w t)=beat (t+n) :=
  Sound.normal (steady n (field n).1 (by rw [physical];exact lower _ _ _) (veto n w h) t)

theorem late (i : Int) (h : i=212 ∨ i=210) (t : Nat) :
    face (delayed n i t)=beat (t+n) := by
  have a : Off (flip (run (board n true) 182) (site n+i)) (site n) := by
    rcases h with rfl|rfl
    · exact lateLeft n
    exact lateRight n
  apply Sound.normal
  apply steady n (pairField n).1 _ a
  intro j
  rw [flip,trial,if_neg (by omega)]
  exact (pairField n).1.2 j

theorem safe (h : w≠key) (t : Nat) :
    ¬alarmBit.fires (history n w t) ∧ history n w (t+13) 0=history n w t 0 := by
  refine ⟨fun u => ordinary _ ((intact n w h t).symm.trans ((alarmBit_iff _).mp u)),?_⟩
  have a := intact n w h (t+13)
  rw [show t+13+n=t+n+13 by omega,Sound.period] at a
  exact congrArg (fun x => x.2.2.2) (a.trans (intact n w h t).symm)

theorem sound : Break (board 0 true) 1169 :=
  Sound.failure (lower _ _ _) (first 0) (by decide) (by decide)

theorem samples :
    Port.Clear (board 0 true) 88 ∧ Port.sample (board 0 true) 88=false :=
  Port.necessary ⟨lower _ _ _,fun i l => (first 0).2 i (by unfold stamp;omega)⟩ (n:=88) sound

theorem decision :
    ((∃t,alarmBit.fires (history 0 w t)) ↔ w=key) ∧
    ((∃t,history 0 w (t+13) 0≠history 0 w t 0) ↔ w=key) := by
  by_cases h : w=key
  · rw [h,ordinaryRoute]
    exact ⟨iff_of_true ⟨_,sound.first.1⟩ rfl,iff_of_true sound.failed rfl⟩
  exact ⟨iff_of_false (fun ⟨t,g⟩ => (safe 0 w h t).1 g) h,
    iff_of_false (fun ⟨t,g⟩ => g (safe 0 w h t).2) h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime
