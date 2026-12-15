import Rule30.DoubleTapePentRadixClockGap
import Rule30.DoubleTapePentRadixFifoExample

/-!
For one input the column repeats after 13132 ticks. Another
input on the same cyclic tape (01, ε) breaks this equality. The first departure can be caused at
an arbitrarily late round by a single physical bit flip.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Clock.Demo
open Example (side)

abbrev cycle := Example.cycle
set_option Elab.async false

def start := (encode cycle).row Block.one.bits
def current (i : Nat) := run start (date i)
def altered (i : Nat) := Clock.altered cycle Block.one.phase i (side i)
def edited (i : Nat) := column cycle Block.one.phase i (side i)

theorem header (j : Int) : (encode cycle).row Block.empty.bits j≠start j ↔ j= -2 := by
  rw [start,built,built]
  exact Stream.single _ _

theorem running : ¬Halts CTS.next CTS.halted (CTS.initial cycle.program Block.one.bits) := by
  rintro ⟨i,h⟩
  change CTS.halted (cycle.source .one i) at h
  rw [CTS.halted,Example.active] at h
  split at h <;> cases h

theorem regular (t : Nat) : run start (13132+t) (-535)=run start t (-535) := by
  apply Classical.byContradiction
  exact fun f => running ((heartbeat cycle .one).mpr ⟨t,f⟩)

theorem stopped : Halts CTS.next CTS.halted (CTS.initial cycle.program Block.both.bits) :=
  ⟨2,rfl⟩

theorem different : ∃ t,run ((encode cycle).row Block.both.bits) (13132+t) (-535)≠
    run ((encode cycle).row Block.both.bits) t (-535) :=
  (heartbeat cycle .both).mp stopped

theorem pair (i : Nat) : pins (state cycle Block.one.phase i)=(!side i,side i) := by
  have h := represents cycle .one i
  rw [Example.word] at h
  by_cases k : i%2=0
  · rw [if_pos k] at h
    rw [show state cycle Block.one.phase i=Block.one.phase from h,side,
        decide_eq_false (by omega)]
    rfl
  rw [if_neg k] at h
  rw [show state cycle Block.one.phase i=Block.both.phase from h,side,decide_eq_true (by omega)]
  rfl

theorem serial (i : Nat) :
    current i (-253)=(!side i) ∧ current i (-250)=side i ∧
    run (current i) 4 (-251)=(!side i) ∧ run (current i) 5 (-251)=side i := by
  have a := offer cycle Block.one.phase i
  rw [pair] at a
  rw [current,start,built]
  exact ⟨a.pair.1,a.pair.2,a.read⟩

theorem target (i : Nat) : Target cycle Block.one.phase i (side i) := by
  rw [Target,pair];cases side i <;> rfl

theorem single (i : Nat) (j : Int) :
    altered i j≠current i j ↔ j=if i%2=1 then -250 else -253 := by
  rw [current,start,built,altered,edit_site,position,pin,side]
  by_cases h : i%2=1 <;> simp [h]

theorem checked (i t : Nat) :
    edited i t=if t<date i then run start t (-535)
      else run (altered i) (t-date i) (-535) := by
  rw [edited,column,start,built];rfl

/-- Compare on every tick. The two samples in a comparison can
lie on either side of the change. -/
theorem gap (i t : Nat) :
    edited i (13132+t)≠edited i t ↔
      t%6566=1253 ∧ (i≤t/6566 ∨ (i=t/6566+2 ∧ i%2=0)) := by
  have g := (target i).change_live running t
  rw [changed,show cycle.size=2 by rfl] at g
  refine g.trans ?_
  unfold turn
  rw [show cycle.size=2 by rfl]
  simp only [ne_eq,decide_eq_decide]
  omega

theorem persistent (i j : Nat) (h : i≤j) :
    edited i (13132+(6566*j+1253))≠edited i (6566*j+1253) ∧
      ∀ u<6566, u≠1253 → edited i (13132+(6566*j+u))=edited i (6566*j+u) := by
  refine ⟨(gap _ _).mpr (by omega),?_⟩
  intro u l d
  apply Classical.byContradiction
  exact fun e => d (by have := ((gap _ _).mp e).1;omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Clock.Demo
