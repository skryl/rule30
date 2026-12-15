import Rule30.DoubleRelayPortSimulation

/-!
One unedited orbit returns the queue 1 at alternately two and
four passes' separation. The queue 11 makes exactly one return
per six passes. The same script keeps the empty detector quiet.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay

def loop (n : Nat) : State := [1,4,3,2,1,2][n%6]!
def seed := Stream.input (board 0) 1
def doubleWord := alarm 4

theorem stepLoop (n : Nat) : action (phase n) (loop n)=loop (n+1) := by
  have e : ∀ i : Fin 6, action (phase i.val) (loop i.val)=loop (i.val+1) := by decide +kernel
  have a := e ⟨n%6,by omega⟩
  exact (by
    simpa only [phase,loop,show n%6%3=n%3 by omega,show n%6%6=n%6 by omega,
      show (n%6+1)%6=(n+1)%6 by omega] using a)

theorem cycle (n : Nat) : state 0 1 n=loop n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [recur,ih,show control 0 n=phase n by simp [control],stepLoop]

theorem cycleEvents (q : State) (t : Nat) :
    (alarm q).fires (run seed t) ↔ ∃ n, t=6566*n+1118 ∧ loop (n+1)=q := by
  rw [seed,events]
  simp only [cycle]

theorem nonzero (n : Nat) : loop n≠0 := by
  have e : ∀ i : Fin 6, loop i.val≠0 := by decide +kernel
  simpa only [loop,show n%6%6=n%6 by omega] using e ⟨n%6,by omega⟩

theorem quiet (t : Nat) : ¬emptyAlarm.fires (run seed t) := by
  rw [emptyAlarm,cycleEvents]
  exact fun ⟨i,_,h⟩ => nonzero _ h

theorem full (n : Nat) : loop n=4 ↔ n%6=1 := by
  have e : ∀ i : Fin 6, loop i.val=4 ↔ i.val=1 := by decide +kernel
  simpa only [loop,show n%6%6=n%6 by omega] using e ⟨n%6,by omega⟩

theorem oneLetter (n : Nat) : loop n=1 ↔ n%6=0 ∨ n%6=4 := by
  have e : ∀ i : Fin 6, loop i.val=1 ↔ i.val=0 ∨ i.val=4 := by decide +kernel
  simpa only [loop,show n%6%6=n%6 by omega] using e ⟨n%6,by omega⟩

theorem flashes (t : Nat) :
    doubleWord.fires (run seed t) ↔ ∃ k, t=39396*k+1118 := by
  rw [doubleWord,cycleEvents]
  constructor
  · rintro ⟨n,u,h⟩
    rw [full] at h
    exact ⟨n/6,by omega⟩
  rintro ⟨k,u⟩
  exact ⟨6*k,by omega,(full _).mpr (by omega)⟩

theorem gaps (t : Nat) :
    singleWord.fires (run seed t) ↔ ∃ k, t=39396*k+20816 ∨ t=39396*k+33948 := by
  rw [singleWord,cycleEvents]
  constructor
  · rintro ⟨n,u,h⟩
    rw [oneLetter] at h
    exact ⟨n/6,by omega⟩
  rintro ⟨k,u|u⟩
  · exact ⟨6*k+3,by omega,(oneLetter _).mpr (by omega)⟩
  exact ⟨6*k+5,by omega,(oneLetter _).mpr (by omega)⟩

theorem shifted (i d : Nat) (h : i%3=d%3) (n : Nat) :
    future 0 i (loop d) n=loop (d+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : control 0 (i+n)=phase (d+n) := by
      apply Fin.ext;unfold control phase;dsimp;omega
    rw [future,ih,e,stepLoop];rfl

theorem pendingOne (k : Nat) :
    Slot 0 (6*k+4) (run seed (39396*k+20361)) (pending false) ∧
    Slot 0 (6*k+6) (run seed (39396*k+33493)) (pending false) := by
  have a := written 0 1 (6*k+3)
  have b := written 0 1 (6*k+5)
  rw [cycle,(oneLetter _).mpr (by omega),show 6566*(6*k+3)+663=39396*k+20361 by omega] at a
  rw [cycle,(oneLetter _).mpr (by omega),show 6566*(6*k+5)+663=39396*k+33493 by omega] at b
  exact ⟨a,b⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay
