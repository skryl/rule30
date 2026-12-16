import Rule30.DoubleRelayBobbinTrackTwinSource
import Rule30.DoubleRelayBobbinTrackInputCost
import Rule30.TrackSpanOrigin
/-!
Increasing the initial counter of a one-label infinite program
gives arbitrarily long actual inputs to either fixed compiler.
-/
namespace Rule30.Copper.GuardForever
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age)
set_option Elab.async false
set_option maxRecDepth 8192

def away : Fin 1 → Two.Instr (Fin 1) := fun _ => .incX 0
def start (n : Nat) : Two.Config (Fin 1) := ⟨0,n,0⟩
def fixed (n : Nat) := Track.Fixed.input away (start n)
def twin (n : Nat) := Track.Twin.Fixed.seed away (start n)

theorem never (n : Nat) : ¬Halts (Two.step away) (Two.stopped away) (start n) := by
  rintro ⟨_,h⟩
  cases h

theorem counter (n : Nat) : n≤Universal.number away (start n) := by
  have g : n≤11^n := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (by decide) n)
  change n≤Universal.pack (Universal.data away) n 0 0 0 0
  rw [Universal.pack]
  simp only [Nat.pow_zero,Nat.mul_one]
  exact Nat.le_trans g (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

theorem alphabet {α : Type} (a : Track.Alphabet α) (c : Track.Controller α) (w : List α) :
    w.length≤(a.input c w).length := by
  have p : 0<a.size c := a.size_pos c
  exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega :
    0<a.size c+16*a.B)) (a.input_lower c w))

theorem small {m : Nat} (s : Two.Config (Fin m)) :
    s.x≤(Weave.Counter.Small.input s).length := by
  rw [Weave.Counter.Small.input,List.length_map,Weave.Counter.compact,Weave.Counter.length]
  exact Nat.le_of_lt (Weave.Counter.fits_compact s).1

theorem twins {m : Nat} (s : Two.Config (Fin m)) :
    s.x≤(Track.Twin.compact s).length := by
  rw [Track.Twin.compact_length]
  have z : s.x<2^s.x := Nat.lt_two_pow_self
  have y : 0<2^s.y := Nat.two_pow_pos _
  omega

theorem fixed_word (n : Nat) :
    n≤(Track.Binary.word Universal.program
        (Track.Fixed.start (Universal.number away (start n)))).length :=
  Nat.le_trans (counter n) (Nat.le_trans (small (Track.Fixed.start _))
    (alphabet _ _ _))

theorem twin_word (n : Nat) :
    n≤(Track.Twin.word Universal.program (Universal.initial away (start n))).length :=
  Nat.le_trans (counter n) (Nat.le_trans (twins (Universal.initial away (start n)))
    (alphabet _ _ _))

end Rule30.Copper.GuardForever
