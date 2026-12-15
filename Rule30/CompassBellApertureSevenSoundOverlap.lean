import Rule30.CompassBellApertureSevenSoundCalendar

/-! The common read is strictly after each positive launch and
strictly before its Queue command ends. The same is true of the
oscillator break and the two adjacent lows. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Later
open Rotor.Front.Pair.Compass.Queue
open SparseTag

variable (xs : Bits) (n : Nat)

theorem short (b : Bool) : Tide.entry xs n b<2^count xs.length n := by
  have h := (Rotor.Front.Pair.Compass.Queue.range 0 (Tide.raw xs n b)).2
  rw [Rotor.Front.Pair.Compass.Queue.limit,Nat.zero_add,Tide.length] at h
  have u := (Tide.lower xs.length n).1
  apply Nat.lt_of_le_of_lt h
  have z := Nat.two_pow_pos (3*Tide.size xs.length n)
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0<2)
    (show 3*Tide.size xs.length n+1≤count xs.length n by unfold count Tide.address;omega))
  rw [Nat.pow_succ]

  omega

theorem later :
    Tide.entry xs n true<Tide.age xs n ∧ Tide.age xs n<Tide.rank xs.length n := by
  have h := Tide.arrival xs n
  have a : 0<Tide.entry xs n true := (Rotor.Front.Pair.Compass.Queue.range _ _).1
  have u : 0<Tide.rank xs.length n := (Rotor.Front.Pair.Compass.Queue.range _ _).1
  have l : 2^(Tide.address xs.length n)≤Tide.rank xs.length n :=
    Nat.le_of_dvd u (Rotor.Front.Pair.Compass.Queue.aligned _ _)
  have g := Nat.pow_le_pow_right (by decide : 0<2)
    (show 3*Tide.size xs.length n+2≤Tide.address xs.length n by
      unfold Tide.address Tide.size Tide.index Ratio.index;omega)
  rw [Nat.pow_succ] at g
  have b := Tide.entryLt xs n
  omega

theorem time :
    let q := Extended.pair xs n
    q.time<horizon xs.length n ∧ horizon xs.length n<2*q.time := by
  have p : (Extended.pair xs n).time=ref.P*Tide.age xs n := by
    rw [Envelope.Pair.time,Extended.age];rfl
  have h := Tide.arrival xs n
  obtain ⟨a,l⟩ := later xs n
  rw [horizon]
  dsimp only
  rw [p]
  constructor
  · exact Nat.mul_lt_mul_of_pos_left l ref.positive
  have g := Nat.mul_lt_mul_of_pos_left
    (show Tide.rank xs.length n<Tide.age xs n+Tide.age xs n by omega) ref.positive
  rw [Nat.mul_add,←Nat.two_mul] at g
  exact g

theorem inside (j : Nat) (l : 4*j≤horizon xs.length n) :
    let q := Extended.pair xs n
    let t := horizon xs.length n
    let F := Shell.date t j
    let k := Tide.index xs.length n
    q.start true k<t ∧ t<F ∧ F+98<q.start true (k+1) := by
  let q := Extended.pair xs n
  have e : q.start true (Tide.index xs.length n)=q.time := q.markedTime
  have a : Shell.date q.time q.time<q.start true (Tide.index xs.length n+1) :=
    (q.timer _ (Nat.le_refl _)).2.1
  have u : q.time<horizon xs.length n ∧ horizon xs.length n<2*q.time := time xs n
  refine ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq e) u.1,?_,?_⟩
  · unfold Shell.date;omega
  apply Nat.lt_trans _ a
  unfold Shell.date
  omega

theorem reports (b : Bool) {i : Nat} (h : (Extended.pair xs n).Live b i) :
    let q := Extended.pair xs n
    (clock xs n b).RawReport (Fast.shape Extended.prog) 3 i 0 ↔
      Mark (q.tape b i) := by
  let q := Extended.pair xs n
  let c := clock xs n b
  have g := (c.rawMarkedStep (p:=Envelope.target SparseTag.target) (loaded xs n b)
    (c.start (p:=Extended.prog) (w:=Tide.raw xs n b) rfl) i).symm
  change c.RawReport _ _ _ _ ↔ (Envelope.target SparseTag.target).marked (q.stateAt b i) at g
  rw [q.copyAt b h] at g
  exact g

theorem advancing (b : Bool) {i : Nat} (h : (Extended.pair xs n).Live b i) :
    let c := clock xs n b
    let q := Extended.pair xs n
    let s := q.stateAt b i
    let a := Flare.Focus.Path.elapsed Extended.prog (Tide.raw xs n b) i
    c.State s a ∧ c.parse (c.row a) (3*i) s.tape=true ∧
    ∃u,0<u ∧ (∀d,c.RawMove (Fast.shape Extended.prog) (c.row a) d ↔ d=u) ∧
      a+u=Flare.Focus.Path.elapsed Extended.prog (Tide.raw xs n b) (i+1) ∧
      c.State (CTS.next s) (a+u) :=
  Flare.Focus.Path.move (loaded xs n b) (w:=Tide.raw xs n b) rfl ((Extended.pair xs n).active b h)

end Rule30.Watched.Control.Seven.Edge.Sound.Later
