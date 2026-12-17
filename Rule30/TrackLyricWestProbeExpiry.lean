import Rule30.TrackLyricWestProbeDepth

/-! Every live expiration comes from a genuine Queue opening.
This rules out spurious visits between two consecutive commands,
including in a computation which never terminates. -/
namespace Rule30.TrackLyric.West.Probe.Stretch
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 1500

variable {p : CTS.Program} {P w v : Word} {k n t b q d r u i j : Nat}
  {z y : List Pair} {f : Nat → Pair}

theorem waitPositive (h : live p f b q i=some (d,z))
    (l : i≤j) (m : live p f b q j=some (0,y)) : i+d≤j := by
  induction d generalizing i z with
  | zero => omega
  | succ d ih =>
    have pos : i<j := by
      by_cases a : i=j
      · rw [a,m] at h;cases h
      omega
    have g : live p f b q (i+1)=some (d,z++[f (b+i+1)]) := by rw [live,h,update]
    have := ih g pos
    omega

theorem firstBound (l : beginTime p n≤t)
    (e : station p f n t=some (0,y)) : initial p n≤t := by
  have g := waitPositive (p:=p) (f:=f) (b:=beginTime p n) (q:=startDelay p n)
    (i:=0) (d:=startDelay p n) (z:=[]) rfl (Nat.zero_le _) e
  unfold startDelay at g
  omega

theorem nextBound (e : station p f n t=some (0,z)) (h : reply p z=some d)
    (a : beginTime p n≤t) (l : t<u) (m : station p f n u=some (0,y)) : t+d≤u := by
  have c : live p f (beginTime p n) (startDelay p n) (t-beginTime p n+1)=
      some (d-1,[f (t+1)]) := by
    unfold station at e
    rw [live,e,update,h,Nat.add_sub_of_le a]
    rfl
  have g := waitPositive (j:=u-beginTime p n) c (by omega) m
  omega

theorem after (o : opening p w k t) (g : arrives p w k t) (x : w≠[])
    (l : date p w k t<u) (m : station p (trace p w) w.length u=some (0,y)) :
    ∃r,opening p w (k+1) r ∧ date p w (k+1) r≤u := by
  obtain ⟨a,c,i,s,h,e⟩ := g
  have q := measuredRank o a c h (Nat.add_sub_of_le (Nat.le_of_lt (pos h))).symm
  have f := reading q
  cases d : line p w k with
  | nil =>
    have b : reply p (rawData (trace p w) s (date p w k t-s))=none := by
      rw [reply,f,d];rfl
    have z := endAt (by unfold station at e;exact e) b
    have j := earlier (by unfold station at m;rw [m];simp) z
    omega
  | cons b v =>
    refine ⟨_,Clock.advance o d,?_⟩
    rw [←lengthened d x c q]
    apply nextBound e _ i l m
    rw [reply,f,d];rfl

theorem visited (l : beginTime (table P) (true::v).length≤u)
    (e : station (table P) (trace (table P) (true::v)) (true::v).length u=some (0,z)) :
    ∃k t,0<k ∧ opening (table P) (true::v) k t ∧ date (table P) (true::v) k t=u := by
  apply Classical.byContradiction
  intro none
  have all (j : Nat) : ∃t,opening (table P) (true::v) (j+1) t ∧
      date (table P) (true::v) (j+1) t≤u := by
    induction j with
    | zero =>
      refine ⟨_,(Clock.start P v).1,?_⟩
      rw [date,Roll.tail];exact firstBound l e
    | succ j ih =>
      obtain ⟨t,o,g⟩ := ih
      have y : date (table P) (true::v) (j+1) t<u := Nat.lt_of_le_of_ne g
        (fun h => none ⟨_,_,Nat.succ_pos _,o,h⟩)
      exact after o (every o (Nat.succ_pos _)) (by simp) y e
  obtain ⟨t,o,d⟩ := all u
  have g := o.long
  unfold date stamp at d
  omega

end Rule30.TrackLyric.West.Probe.Stretch
