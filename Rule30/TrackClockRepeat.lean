import Rule30.TrackClockWheel
import Rule30.DoubleRelayBobbinTrackLatchScript

namespace Rule30.TrackClock

open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line config cursor)
open ForwardLoom.Spur
set_option Elab.async false

variable {p : CTS.Program} {w P : Word} {k i j t n a b : Nat}

/-! The nonerasing latch runs forever. Its timing-only detector
can start on any later command without an absolute time origin. -/
variable {H : Prop}

def train (P w : Word) := strobes (Latch.table P) (Weave.input w)

theorem honest (e : Latch.Emitter P w H) (h : hit (train P w) j) :
    Triple (Latch.initial P w) j := by
  have a (i : Nat) : line (Latch.table P) (Weave.input w) i≠[] := e.ongoing i
  exact ⟨realHigh (a _) h.1,realHigh (a _) h.2.1,realHigh (a _) h.2.2⟩

theorem passSignal (e : iterateSource CTS.next (Latch.initial P w) j=Latch.seed P) :
    hit (train P w) j := by
  have first : marked (Latch.seed P) := by
    refine ⟨rfl,?_⟩
    change accepts (1+body [false,false,true,false,false,false,false,false,false,false,false,false])
    unfold accepts
    decide
  have second : marked (iterateSource CTS.next (Latch.seed P) 10) := by
    have d := Weave.middleAt (Latch.machine P).compile (false,[false])
    rw [show 8*(false,[false]).2.length=8 from rfl] at d
    rw [Latch.seed,show (10:Nat)=8+2 from rfl,Code.plus,d]
    refine ⟨rfl,?_⟩
    change accepts (1+body [true,false,false,false,false,false,false,false])
    unfold accepts
    decide

  have third : marked (iterateSource CTS.next (Latch.seed P) 20) := by
    rw [Latch.seed,Latch.half]
    refine ⟨rfl,?_⟩
    change accepts (1+body Latch.suffix)
    unfold accepts
    decide
  unfold hit train
  refine ⟨qualifies ?_,qualifies ?_,qualifies ?_⟩
  · change marked (iterateSource CTS.next (Latch.initial P w) j)
    rw [e];exact first
  · change marked (iterateSource CTS.next (Latch.initial P w) (j+10))
    rw [Code.plus,e];exact second
  change marked (iterateSource CTS.next (Latch.initial P w) (j+20))
  rw [Code.plus,e];exact third


theorem pattern (g : Latch.Emitter P w H)
    (e : iterateSource CTS.next (Latch.initial P w) j=Latch.seed P) (i : Nat) :
    hit (train P w) (j+i) ↔ i%40=0 := by
  constructor
  · intro h
    have r := honest g h
    apply (Latch.triple_iff P i).mp
    unfold Triple High
    rw [←e,←Code.plus,←Code.plus,←Code.plus,←Nat.add_assoc,←Nat.add_assoc j i 20]
    exact r
  intro h
  obtain ⟨u,rfl⟩ := Nat.dvd_of_mod_eq_zero h
  apply passSignal
  rw [Code.plus,e,Latch.cycle]


theorem lateHit (f : Nat → Nat) (k j : Nat) :
    hit (fun i=>f (k+i)) j ↔ hit f (k+j) := by
  simp only [hit,gap,Nat.add_assoc]

theorem periodic (g : Latch.Emitter P w H) :
    (∃t,∀i,hit (train P w) (t+i) ↔ i%40=0) ↔ H := by
  constructor
  · rintro ⟨t,h⟩
    exact g.explicit.mp ⟨_,honest g ((h 0).mpr rfl)⟩
  intro h
  obtain ⟨t,v⟩ := g.stable h
  exact ⟨_,pattern g (v 0).1⟩

theorem listen (g : Latch.Emitter P w H) (k : Nat) :
    reports (fun i=>train P w (k+i)) ↔ H := by
  constructor
  · rintro ⟨j,d⟩
    exact g.explicit.mp ⟨_,honest g ((lateHit ..).mp d)⟩
  intro h
  obtain ⟨t,a⟩ := (periodic g).mpr h
  exact ⟨t+39*k,(lateHit ..).mpr (by
    rw [show k+(t+39*k)=t+40*k by omega]
    exact (a _).mpr (Nat.mul_mod_right ..))⟩

/-- Whenever the signal has settled, starting at an arbitrary pulse
and collecting the next sixty gaps suffices to get a report. -/
def block (f : Nat → Nat) (k : Nat) :=
  ∃j,j<60 ∧ notice (fun i=>f (k+i)) j=true


theorem blocked (g : Latch.Emitter P w H) (k : Nat) (d : block (train P w) k) : H := by
  obtain ⟨j,_,b⟩ := d
  exact (listen g k).mp ((window _).mp ⟨j,b⟩)

theorem sixty (g : Latch.Emitter P w H) :
    (∃ t,∀k,t≤k → block (train P w) k) ↔ H := by
  constructor
  · rintro ⟨t,d⟩
    exact blocked g t (d t (Nat.le_refl _))
  intro h
  obtain ⟨t,a⟩ := (periodic g).mpr h
  refine ⟨t,?_⟩
  intro k u
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le u
  let d := (40-i%40)%40
  have b : (i+d)%40=0 := by unfold d;omega
  have l : d<40 := Nat.mod_lt _ (by decide)
  refine ⟨d+20,by omega,(firing _ _).mpr ⟨d,rfl,(lateHit ..).mpr ?_⟩⟩
  rw [Nat.add_assoc]
  exact (a _).mpr b

theorem tests (g : Latch.Emitter P w H) (start : Nat → Nat)
    (later : ∀t,∃i,t≤start i) :
    (∃i,block (train P w) (start i)) ↔ H := by
  constructor
  · rintro ⟨i,b⟩
    exact blocked g _ b
  intro h
  obtain ⟨t,v⟩ := (sixty g).mpr h
  obtain ⟨i,a⟩ := later t
  exact ⟨i,v _ a⟩


theorem sharp (g : Latch.Emitter P w H) (h : H) (n : Nat) :
    ∃ k, n≤k ∧ ∀j,j<60 →
      (notice (fun i=>train P w (k+i)) j=true ↔ j=59) := by
  obtain ⟨t,a⟩ := (periodic g).mpr h
  refine ⟨t+(40*n+1),by omega,?_⟩
  intro j hj
  rw [firing]
  constructor
  · rintro ⟨v,d,l⟩
    rw [lateHit,Nat.add_assoc,a] at l
    omega
  rintro rfl
  refine ⟨39,rfl,?_⟩
  rw [lateHit,Nat.add_assoc,a]
  omega

variable (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def repeatClock := Walker.time Latch.Script.program (Latch.Script.tape q s).length
  (Latch.Script.board q s)

theorem repeatResult :
    (∃t,∀i,hit (repeatClock q s) (t+i) ↔ i%40=0) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  periodic (Latch.Script.correct q s)

theorem lateStart (k : Nat) :
    reports (fun i=>repeatClock q s (k+i)) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  listen (Latch.Script.correct q s) k

theorem intermittent (start : Nat → Nat) (later : ∀t,∃i,t≤start i) :
    (∃i,block (repeatClock q s) (start i)) ↔ Halts (Two.step q) (Two.stopped q) s :=
  tests (Latch.Script.correct q s) start later


end Rule30.TrackClock
