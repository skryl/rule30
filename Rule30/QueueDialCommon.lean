import Rule30.QueueDialTriTransport

/-!
One orbit contains all eight genuine Queue paths, starting at the
ages of their eight tapes. The first clock starts immediately.
Its anchor is the nonhalting 010 instance of Tri.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Common
open Vote (Bits)
open Tri (machine shape state duration stage)
open Flare.Focus.Path (live)
open Ruler (frame)

def anchor : Bits := ⟨false,true,false⟩
def warm := 6*duration anchor
def core := Shift.clock (Tri.base anchor) warm 0 7 (by decide) 733
def phase (v : Bits) := Binary.age 0 (Tri.tape v)-733
def line (v : Bits) := Shift.clock core (phase v) 0 1 (by decide) (Binary.age 0 (Tri.tape v))
def start (v : Bits) := 112*phase v
def launch (v : Bits) := 112*(phase v+duration v)
def pin := Tri.d+24-↑(112*duration anchor)

variable (v : Bits)

theorem initial : phase v≤146 ∧ phase v+733=Binary.age 0 (Tri.tape v) := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem period : core.P=112 := rfl

theorem loaded : Binary.Loaded (line v) machine :=
  Shift.loaded _ _ _ _ _ _ (Shift.loaded _ _ _ _ _ _ (Tri.mounted anchor))

theorem delayed :
    (line v).x=run core.x (start v) ∧ (line v).P=112 ∧
    start v+(line v).P*duration v=launch v := by
  have u : (line v).P=112 := rfl
  refine ⟨?_,u,?_⟩
  · unfold line
    simp only [Shift.clock,period,start]
  rw [u,start,launch,Nat.mul_add]

theorem advance (i : Nat) (a : live machine (Tri.tape v) (i+1)) :
    let c := line v
    let n := Binary.elapsed machine (Tri.tape v) i
    let s := state v i
    Binary.State c s n ∧ Binary.parse c 13 (c.row n) i s.tape=true ∧
    ∃ k,0<k ∧ (∀z,Binary.Move c shape (c.row n) z ↔ z=k) ∧
      n+k=Binary.elapsed machine (Tri.tape v) (i+1) ∧
      Binary.State c (CTS.next s) (n+k) :=
  Binary.move (loaded v) rfl a

theorem generated :
    let c := line v
    let n := duration v
    Binary.State c (state v 8) n ∧ Binary.parse c 13 (c.row n) 8 (Tri.output v)=true ∧
      run c.x (c.P*n)=run core.x (launch v) := by
  have h := advance v 8 (Tri.here v)
  dsimp only at h ⊢
  rw [Tri.whenRead,(Tri.generated v).2.2] at h
  exact ⟨h.1,h.2.1,by rw [(delayed v).1,←run_add,(delayed v).2.2]⟩

private theorem shiftRaw (c : Fast.Clock) (u : Nat) :
    (Shift.clock c u 0 7 (by decide) 733).x=run c.x (c.P*u) := rfl

theorem basis : core.x=run (Tri.initial anchor) (16*warm) := by
  rw [core,shiftRaw]
  simp only [Tri.base]

theorem atAnchor : run core.x (112*duration anchor)=stage anchor := by
  rw [basis,←run_add,show 16*warm+112*duration anchor=Tri.date anchor by
    unfold warm Tri.date;omega,Tri.arrive]

theorem quiet (i : Nat) : ¬Watched.Control.Seven.Edge.Sound.Port.Vertical.three core.x i := by
  rw [basis]
  rintro ⟨g,a,b,c⟩
  rw [←run_add] at a b c
  exact Tri.no anchor (by decide) (16*warm+i)
    ⟨by omega,by rwa [show 16*warm+i-2=16*warm+(i-2) by omega],
     by rwa [show 16*warm+i-1=16*warm+(i-1) by omega],c⟩

theorem taps :
    core.tap 17=pin ∧ core.tap 14=pin+6 ∧ core.tap 9=pin+17 := by
  have y := Tri.taps anchor
  simp only [Tri.clock,Shift.tap,Nat.zero_add,Nat.mul_zero,Int.natCast_zero,Int.add_zero] at y
  have e : (Tri.base anchor).P=16 := rfl
  simp only [core,Shift.tap,Nat.zero_add,e]
  unfold pin warm
  unfold Tri.date at y
  omega

theorem located (n : Nat) (j : Nat) :
    (line v).row n ((line v).tap j)=frame core.x (start v+112*n) (core.tap j) := by
  rw [line,Shift.bit,Nat.zero_add,Shift.scale,Nat.pow_zero,Nat.one_mul,
    Fast.Clock.row,period,Nat.mul_add,start]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Common
