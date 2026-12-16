import Rule30.DoubleRelayBobbinTrackLatchScript

/-! One fixed four-label counter program, interpreted by the fixed eight-phase latch. Swapping the input counters changes whether the terminal cycle is reached. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Mirror
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

/-- X and Y are decreased alternately. Exhausting X first reaches
the stop label. Exhausting Y first gives unbounded growth. -/
def program : Bobbin.Script.Table 4 := fun i =>
  match i.val with
  | 0 => .decX 1 2
  | 1 => .decY 0 3
  | 2 => .halt
  | _ => .incY 3

def start (x y : Nat) : Bobbin.Script.State 4 := ⟨0,x,y⟩

def halts (x y : Nat) := Halts (Two.step program) (Two.stopped program) (start x y)

theorem decides (x y : Nat) : halts x y ↔ x≤y := by
  induction x generalizing y with
  | zero => exact ⟨fun _ => Nat.zero_le _,fun _ => ⟨1,rfl⟩⟩
  | succ x ih =>
    cases y with
    | zero =>
      refine ⟨?_,by omega⟩
      rintro ⟨n,e⟩
      cases n with
      | zero =>
        change Two.Instr.decX (1 : Fin 4) 2=.halt at e
        contradiction
      | succ n =>
        cases n with
        | zero =>
          change Two.Instr.decY (0 : Fin 4) 3=.halt at e
          contradiction
        | succ n =>
          have grow (n y : Nat) :
              iterateSource (Two.step program) (⟨3,x,y⟩ : Bobbin.Script.State 4) n =
                ⟨3,x,y+n⟩ := by
            induction n generalizing y with
            | zero => rfl
            | succ n h =>
              rw [show y+(n+1)=y+1+n by omega]
              exact h (y+1)
          change Two.stopped program (iterateSource (Two.step program)
              (⟨3,x,0⟩ : Bobbin.Script.State 4) n) at e
          rw [grow] at e
          change Two.Instr.incY (3 : Fin 4)=.halt at e
          contradiction
    | succ y =>
      rw [Nat.succ_le_succ_iff,←ih]
      constructor
      · rintro ⟨n,e⟩
        cases n with
        | zero =>
          change Two.Instr.decX (1 : Fin 4) 2=.halt at e
          contradiction
        | succ n =>
          cases n with
          | zero =>
            change Two.Instr.decY (0 : Fin 4) 3=.halt at e
            contradiction
          | succ n => exact ⟨n,e⟩
      rintro ⟨n,e⟩
      exact ⟨n+2,e⟩

def tape (x y : Nat) := Latch.Script.tape program (start x y)
def board (x y : Nat) := Latch.Script.encoding.row (tape x y)

theorem faithful (x y : Nat) :
    (∃n t,Contact.sensor (Queue.data Latch.Script.program).length (board x y) n t) ↔ x≤y :=
  (Latch.Script.moving program (start x y)).trans (decides x y)

theorem different {x y : Nat} (e : x<y) : tape y x≠tape x y := by
  intro h
  have d := (faithful x y).mpr (Nat.le_of_lt e)
  rw [board,←h] at d
  exact Nat.not_le_of_gt e ((faithful y x).mp d)

end Rule30.DoubleRelay.Bobbin.Track.Mirror
