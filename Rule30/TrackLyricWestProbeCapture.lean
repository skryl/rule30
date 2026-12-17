import Rule30.TrackLyricWestProbeWindowClock

/-! A waiting state ignores all input until the cue, then records
exactly the promised pairs. No data survives a transition to a
new delay. -/
namespace Rule30.TrackLyric.West.Probe.Sync
open Rotor.Front.Pair.Compass
open Stretch (rawData)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1500

variable {p : CTS.Program} {f : Nat → Pair} {j b q d m n r h s i : Nat} {v : List Pair}

theorem ignore (a : live p f b q j=some (3*2^h+d,[])) (l : d<3*2^h) :
    live p f b q (j+d)=some (3*2^h,[]) := by
  induction d generalizing j with
  | zero => exact a
  | succ d ih =>
    have k := silence (d:=3*2^h+(d+1)) (j:=h) ⟨by omega,by omega⟩
    have u : live p f b q (j+1)=some (3*2^h+d,[]) := by
      rw [live,a,←Nat.add_assoc (3*2^h) d,update,store,if_pos ⟨rfl,k⟩]
    rw [show j+(d+1)=j+1+d by omega]
    exact ih u (by omega)

theorem save (a : live p f b q j=some (d,rawData f s r)) (l : b+j=s+r)
    (e : r+d=3*2^h) :
    live p f b q (j+d)=some (0,rawData f s (3*2^h)) := by
  induction d generalizing j r with
  | zero => rwa [←e]
  | succ d ih =>
    have no : ¬(rawData f s r=[] ∧ ¬armed (d+1)) := by
      rintro ⟨g,k⟩
      have o := congrArg List.length g
      simp [rawData] at o
      exact k ((show d+1=3*2^h by omega).symm ▸ trigger h)
    have u : live p f b q (j+1)=some (d,rawData f s (r+1)) := by
      rw [live,a,update,store,if_neg no,l,Stretch.ingest]
    rw [show j+(d+1)=j+1+d by omega]
    exact ih u (by omega) (by omega)

theorem full (a : live p f b q j=some (d,[])) (m : 3*2^h≤d) (u : d<2*(3*2^h)) :
    live p f b q (j+d)=some (0,rawData f (b+(j+d)-3*2^h) (3*2^h)) := by
  let r := d-3*2^h
  have e : d=3*2^h+r := by unfold r;omega
  rw [e] at a
  have g := ignore a (show r<3*2^h by omega)
  have x := save (s:=b+(j+r)) (r:=0) (h:=h) g rfl (Nat.zero_add _)
  rw [show b+(j+d)-3*2^h=b+(j+r) by omega,show j+d=j+r+3*2^h by omega]
  exact x

theorem startAt (f : Nat → Pair) (a : fit (startDelay p n) (depth p n i)) :
    live p f (beginTime p n) (startDelay p n) (startDelay p n)=some
      (0,capture p f n i (beginTime p n+startDelay p n)) := by
  have g := full (p:=p) (j:=0) (b:=beginTime p n) (f:=f)
    (q:=startDelay p n) rfl (Nat.le_of_lt a.1) a.2
  rw [Nat.zero_add] at g
  exact g

theorem renew (a : live p f b q j=some (0,v)) (g : reply p v=some d) (m : fit d h) :
    live p f b q (j+d)=some (0,rawData f (b+(j+d)-3*2^h) (3*2^h)) := by
  have z : live p f b q (j+1)=some (d-1,[]) := by rw [live,a,update,g];rfl
  obtain ⟨l,u⟩ := m
  have y := full z (show 3*2^h≤d-1 by omega) (by omega)
  rw [show j+1+(d-1)=j+d by omega] at y
  exact y

theorem earlierState (a : live p f b q j=none) (l : j≤i) : live p f b q i=none := by
  induction l with
  | refl => exact a
  | step _ ih => rw [live,ih,update]

theorem before (a : live p f b q i≠none) (h : pulse p f b q j) : i≤j :=
  Nat.le_of_not_gt (fun e => a (earlierState h.2 e))

theorem once (a : pulse p f b q i) (h : pulse p f b q j) : i=j :=
  Nat.le_antisymm (before a.1 h) (before h.1 a)

end Rule30.TrackLyric.West.Probe.Sync
