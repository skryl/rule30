import Rule30.WatchHeadCanalPatch

/-! The same inspection rejects an empty queue. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Slot
open Compass.Pulse (Word)
open HeadContact (Train)
open Ruler (frame)

variable (s : Slot) {w : Word}

theorem empty (h : launch 0 w+s.u=launch s.j []) (hj : 4≤s.j) :
    Input (run (s.row w) s.time) s.base false := by
  obtain ⟨l,f,_⟩ := mounted (s.source w) s.time s.n
  have e : age s.j w+s.u=2^(s.j+1)*2 := by
    rw [age,Nat.pow_succ];rw [vacant] at h;omega
  apply assemble (x:=run (s.row w) s.time) (b:=s.base) l f
  · have q := s.high w s.u s.pin (Int.le_refl _)
    rw [frame,show (train s.z).period*s.u=s.time from rfl,
      show s.pin+↑s.time=s.base+31 by unfold pin;omega,
      show s.pin-s.root=(train s.z).ray (s.j+1) by unfold root;omega,
      e,(train s.z).value] at q
    exact q
  intro i lo hi
  have q := s.high w s.u (i-↑s.time) (by unfold pin;omega)
  rw [frame,show (train s.z).period*s.u=s.time from rfl,Int.sub_add_cancel,e] at q
  rw [q]
  have a := ((train s.z).bounds (s.j+1)).1
  apply (train s.z).clear <;> unfold root pin Train.ray <;> omega

theorem readAll {u : Word} (h : launch 0 w+s.u=launch s.j u) (hj : 4≤s.j) :
    Watched.alarm.eventually (s.row w) ↔ u.head?=some true := by
  cases u with
  | nil => exact iff_of_false (never (s.empty h hj)) (by decide)
  | cons b v => simp [(s.reading h hj).1]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Slot
