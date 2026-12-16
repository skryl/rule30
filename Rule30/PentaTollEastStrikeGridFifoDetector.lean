import Rule30.PentaTollEastStrikeGridFifoPlate

/-! All-tick consequences for the literal spatial Detector. The
one-bit controlled FIFO has a Simulation for every input word.
The two-counter corollaries still require physical delivery. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Plate
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 650

theorem late {x : Row} {P : Nat → Prop}
    (a : ∀t,alarm.fires (run x t) ↔ ∃k,t=524288*k+69537 ∧ P k)
    (b : ∀t,Sparse.probe x t ↔ ∃k,t=524288*k+70515 ∧ P k)
    (t : Nat) :
    (∃v,t≤v ∧ alarm.fires (run x v)) ↔ ∃v,t+978≤v ∧ Sparse.probe x v := by
  constructor
  · rintro ⟨v,l,q⟩
    exact ⟨v+978,by omega,future q⟩
  rintro ⟨v,l,q⟩
  obtain ⟨k,e,p⟩ := (b v).mp q
  exact ⟨524288*k+69537,by omega,(a _).mpr ⟨k,rfl,p⟩⟩

theorem listener (p u : List Bool) (h : p.any id=false) (t : Nat) (l : 524288*p.length≤t) :
    ∃v,t≤v ∧ v<t+524288 ∧ alarm.fires (run ((Append.install p).row u) v) := by
  let j := (t+454750)/524288-p.length
  exact ⟨524288*(p.length+j)+69537,by unfold j;omega,by unfold j;omega,
    (appendTimes p u _).mpr ⟨h,j,rfl⟩⟩

theorem bridge (p : Two.CM.Table) (s : Two.CM.State) (aux : List Bool → List Bool)
    (h : Bridge.Delivery DoubleRelay.Bobbin.Track.Latch.Fixed.program (TrackLyric.Sender.input p s)
      ((Bridge.install aux).row (TrackLyric.Sender.input p s))) (t : Nat) :
    (∃v,t≤v ∧ alarm.fires (run ((Bridge.install aux).row (TrackLyric.Sender.input p s)) v))
      ↔ Two.CM.Terminates p s := by
  have a := (Bridge.cm2 p s aux h (t+978)).1
  rw [Bridge.install,TrackLyric.Release.mountRow] at a ⊢
  exact (late (drain _) (Drain.pulse _) t).trans a

theorem guarded (m : Nat) (p : Two.CM.Table) (s : Two.CM.State) (aux : List Bool → List Bool)
    (h : Bridge.Delivery DoubleRelay.Bobbin.Track.Latch.Fixed.program (TrackLyric.Sender.input p s)
      (run ((Guard.mounted m aux).row (TrackLyric.Sender.input p s)) (Guard.elapsed m))) (t : Nat) :
    (∃v,t≤v ∧ alarm.fires (run ((Guard.mounted m aux).row (TrackLyric.Sender.input p s)) v))
      ↔ Two.CM.Terminates p s := by
  have a := Guard.cm2 m p s aux h (t+978)
  rw [Guard.mounted,TrackLyric.Release.mountRow] at a ⊢
  let u := TrackLyric.Sender.patch (TrackLyric.Sender.input p s) (aux (TrackLyric.Sender.input p s))
  let x := (Guard.install m).row u
  exact (late (x:=x) (P:=fun k => Admission.word (Guard.plan m) x k=[])
    (fun v => admission (Guard.repeats m) u v)
    (fun v => Admission.pulse (Guard.repeats m) u v) t).trans a

theorem cm2 (m : Nat) (p : Two.CM.Table) (s : Two.CM.State) (aux : List Bool → List Bool)
    (h : Bridge.Delivery DoubleRelay.Bobbin.Track.Latch.Fixed.program (TrackLyric.Sender.input p s)
      (run ((Guard.mounted m aux).row (TrackLyric.Sender.input p s)) (Guard.elapsed m))) :
    alarm.eventually ((Guard.mounted m aux).row (TrackLyric.Sender.input p s))
      ↔ Two.CM.Terminates p s := by
  simpa [Detector.eventually] using guarded m p s aux h 0

abbrev Source := Bool × List Bool
def source (p : List Bool) (k : Nat) : Source := (Append.seen p k,Append.queue p k)
def advance (c : Source) : Source := Append.pop c.1 c.2
def stopped (c : Source) := c.2=[]
def atSlot (p u : List Bool) (k : Nat) := run ((Append.install p).row u) (524288*k)

theorem finish (p u : List Bool) (k : Nat) (h : Append.queue p k=[]) :
    alarm.fires (run (atSlot p u k) 69537) := by
  rw [atSlot,←run_add]
  exact (append _ _ _).mpr ⟨k,rfl,h⟩

theorem nextSlot (p u : List Bool) (k : Nat) :
    run (atSlot p u k) 524288=atSlot p u (k+1) := by
  rw [atSlot,atSlot,←run_add,Nat.mul_succ]

theorem safe (p u : List Bool) (k : Nat) (h : Append.queue p k≠[]) :
    ∀t,t<524288 → ¬alarm.fires (run (atSlot p u k) t) := by
  intro t l a
  rw [atSlot,←run_add] at a
  obtain ⟨j,d,q⟩ := (append _ _ _).mp a
  have : j=k := by omega
  exact h (this ▸ q)

def simulation : Simulation advance stopped alarm where
  Rel c x := ∃p u k,c=source p k ∧ x=atSlot p u k
  finish := by
    rintro _ _ ⟨p,u,k,rfl,rfl⟩ h
    exact ⟨69537,finish p u k h⟩
  advance := by
    rintro _ _ ⟨p,u,k,rfl,rfl⟩ h
    exact ⟨524288,by decide,⟨p,u,k+1,(Append.law p k).symm,nextSlot p u k⟩,safe p u k h⟩

theorem init (p u : List Bool) : simulation.Rel (false,p) ((Append.install p).row u) :=
  ⟨p,u,0,(Append.initial p).symm,rfl⟩

theorem correct (p u : List Bool) :
    Halts advance stopped (false,p) ↔ alarm.eventually ((Append.install p).row u) :=
  simulation.correct (init p u)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Plate
