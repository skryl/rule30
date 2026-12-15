import Rule30.QuickStopTripwireExchangeRows
import Rule30.QuickStopBeatClock

/-! Beat's ordinary program, header and three generated taps.
The lower bits now contain the Tripwire receiver. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Exchange.Sender
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fast (Clock Top)
open Flare (inspect)
open Ruler (frame)
open Port.Beat (program current tick tape)
open Port.Beat.Mode (active)
open Watched.Control.Motion.Vault.Ray (walk)

theorem top : Top machine 65 0x3083 := by
  intro i
  have g := upper seed (64+i)
  rw [show (1:Int)+↑(64+i:Nat)=65+↑i by omega,←Nat.testBit_shiftRight,
    show seed>>>64=0x3083 by decide] at g
  exact g

theorem west : Flare.Base machine (-143) 47 := by
  intro i l
  obtain ⟨n,rfl⟩ : ∃n : Nat,i= -↑n := ⟨(-i).toNat,by omega⟩
  have h := Port.Queue.west (Port.Beat.ready active) _ l
  rw [(Port.Beat.ready active).1] at h
  rw [machine,(board baseCheck.1).1]
  exact h

def core : Clock where
  x := machine
  d := 77
  P := 2
  E := Binary.age 0 [true]
  H := top.returns (k:=12) (by decide)
  B j := ((77:Int)-inspect (-143) (2^(1+j))).toNat
  L j := by
    have y := Flare.interior (-143) (2^(1+j))
    rw [show 2*2^j=2^(1+j) by rw [Nat.pow_add],
      show (77:Int)-↑((77:Int)-inspect (-143) (2^(1+j))).toNat=inspect (-143) (2^(1+j)) by omega]
    exact west.changed _

def clock := Port.Beat.later core 2

theorem actual (i : Nat) : clock.row i=frame machine (4+2*i) := by
  rw [clock,Port.Beat.laterRow,Clock.row,show core.P=2 by rfl,show 2*(2+i)=4+2*i by omega]
  rfl

theorem mounted : Binary.Loaded core (program active) := by
  have h : (List.ofFn fun i : Fin (Fast.raw (program active)).length =>
      (0x3083:Nat).testBit (12+i.val))=Fast.raw (program active) := by decide
  apply Eq.trans _ h
  unfold Binary.table
  congr 1
  funext i
  rw [←top]
  exact congrArg machine (show (77:Int)+↑i.val=65+↑(12+i.val:Nat) by omega)

theorem loaded : Binary.Loaded clock (program active) := Binary.read core mounted 2

def Parsed (i t : Nat) (w : Word) :=
  tick active i=t ∧ (current active i).tape=w ∧
    ∀j v,Binary.parse clock 4 (frame machine t) j v=true ↔ i=j ∧ v=w

def Moves (t u : Nat) := t<u ∧ ∀d,Binary.Move clock [1,3] (frame machine t) d ↔ u=t+2*d

theorem parsed {i : Nat} (h : Flare.Focus.Path.live (program active) (tape active) i) :
    Parsed i (tick active i) (current active i).tape := by
  obtain ⟨_,e,l⟩ := Binary.reaches (c:=clock) rfl h
  refine ⟨rfl,rfl,?_⟩
  rw [tick,←actual]
  exact Binary.parsed _ e l

theorem moving {i : Nat} (h : Flare.Focus.Path.live (program active) (tape active) (i+1)) :
    Moves (tick active i) (tick active (i+1)) := by
  obtain ⟨_,_,u,l,q,e,_⟩ := Binary.move (w:=tape active) loaded rfl h
  rw [Moves,tick,tick,←actual,←e]
  exact ⟨by omega,fun d => (q d).trans (by omega)⟩

theorem commands :
    Parsed 0 4 [true] ∧ Moves 4 22 ∧
    Parsed 1 22 [true] ∧ Moves 22 154 ∧
    Parsed 2 154 [true,false,false] := by
  have h {i : Nat} (l : i≤2) : Flare.Focus.Path.live (program active) (tape active) i := by
    intro j e
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> exact fun q => List.cons_ne_nil _ _ q
  exact ⟨parsed (h (i:=0) (by decide)),moving (i:=0) (h (by decide)),
    parsed (h (i:=1) (by decide)),moving (i:=1) (h (by decide)),parsed (h (i:=2) (by decide))⟩

theorem physical :
    clock.tap 1=73 ∧ clock.tap 2=71 ∧ clock.tap 3=70 ∧ clock.tap 4=66 ∧ clock.tap 5=65 ∧
    run machine 4 77=true ∧ run machine 22 93=true ∧
    (run machine 154 224,run machine 154 220,run machine 154 219)=key := by
  simp only [clock,Port.Beat.laterTap]
  refine ⟨core.locate (top.higher 8) 1 ?_,core.locate (top.higher 6) 2 ?_,
    core.locate (top.higher 5) 3 ?_,core.locate (top.higher 1) 4 ?_,core.locate top 5 ?_,
    (top.run 4 8).trans (by decide +kernel),(top.run 22 6).trans (by decide +kernel),data⟩
  all_goals rw [show core.P=2 from rfl];decide +kernel

end Rule30.Quick.Stop.Free.Tripwire.Exchange.Sender
