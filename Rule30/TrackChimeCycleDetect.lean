import Rule30.TrackChimeCycleRoute

/-! Correctness of the external three-pulse reader for every
qualifying active control, including the explicit cycling register. -/
namespace Rule30.TrackChime.Cycle.Board
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
open Beat (Routed)
set_option Elab.async false

variable {P w : Word} {H : Prop} {n : Nat} (a : Board P w)

/-- The map is an existential witness for a change of time coordinate
in the proof. It is never used by the relay or the receiver. -/
theorem matching (h : Latch.Emitter P w H) (lag : Nat) :
    ∃f,Routed (TrackTriplet.pulses P w (adjust w)) (a.received lag) f := by
  classical
  let start := TrackTriplet.arrival P w (adjust w)
  let b := a.delivery lag
  let f := fun t => if r : ∃i,start i=t then b (Classical.choose r) else 0
  have unique (i j : Nat) (r : start i=start j) : i=j := by
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · have : start i<start j := TrackTriplet.growing _ _ _ lt
      omega
    · exact eq
    have : start j<start i := TrackTriplet.growing _ _ _ gt
    omega
  have act (i : Nat) : f (start i)=b i := by
    have r : ∃k,start k=start i := ⟨i,rfl⟩
    dsimp only [f]
    rw [dif_pos r,unique _ _ (Classical.choose_spec r)]
  refine ⟨f,?_,?_,?_⟩
  · rintro _ _ ⟨i,_,rfl⟩ ⟨j,_,rfl⟩ l
    rw [act i,act j]
    exact a.increasing h lag (TrackTriplet.reflects l)
  · rintro _ ⟨i,_,rfl⟩
    rw [act i]
    exact a.aligned h lag i
  intro t
  constructor
  · rintro ⟨i,v,rfl⟩
    rw [a.read h] at v
    exact ⟨_,⟨i,v,rfl⟩,act i⟩
  rintro ⟨_,⟨i,v,rfl⟩,rfl⟩
  exact ⟨i,by rw [a.read h];exact v,(act i).symm⟩

theorem detect (h : Latch.Emitter P w H) (lag : Nat) :
    TrackChime.Trio.locked (a.received lag) ↔ H := by
  obtain ⟨_,r⟩ := a.matching h lag
  rw [TrackChime.Trio.transport r,TrackTriplet.raw]
  exact TrackTriplet.alignedLock h (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))

theorem script (b : Bool) (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) (lag : Nat) :
    TrackChime.Trio.locked ((station Latch.Script.P (Latch.Script.word q s) b).received lag) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (station Latch.Script.P (Latch.Script.word q s) b).detect (Latch.Script.correct q s) lag

theorem depth (j : Nat) : a.device.tap j+↑j≤↑a.d := by
  induction j with
  | zero => rw [Int.natCast_zero,Int.add_zero];exact a.upper _
  | succ j ih =>
    have := a.device.decrease j
    omega

theorem western (u i : Nat) (l : a.d+u≤3*i) :
    a.pin i-↑(a.tick i)< -(u:Int) := by
  have := a.depth (3*i+1)
  unfold pin
  omega

theorem independent (P w : Word) (b : Bool) (n : Nat) :
    HiddenTile.Holly.Home.Sixteen.Ready (run (station P w b).x (17036*n))
      (TagRelay.Apex.Stream.tape Courier.Sink.program 0) (Courier.Sink.state b n) :=
  visit (ready b (TrackUniform.row P w)) n

end Rule30.TrackChime.Cycle.Board
