import Rule30.TrackBeaconNoGate
import Rule30.TrackSpanCounter

/-! All sizes used here are lower bounds on actual compiler
outputs. The longer halting preparations are genuine counter inputs. -/
namespace Rule30.TrackBeacon.Extent
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem number : s.x≤Universal.number p s := by
  rw [Universal.number,Universal.pack]
  have b := Nat.pow_le_pow_left (by decide : 2≤11) s.x
  have c := Nat.lt_two_pow_self (n:=s.x)
  refine Nat.le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<5)))
  refine Nat.le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<3)))
  refine Nat.le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<2)))
  refine Nat.le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<13)))
  exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<7)))

theorem letters {α : Type} (a : Alphabet α) (c : Controller α) (w : List α) :
    w.length≤(Weave.input (a.input c w)).length := by
  rw [Weave.length,Alphabet.input_length]
  have := Nat.le_mul_of_pos_right (w.length+1) (a.size_pos c)
  omega

theorem binary : s.x≤(Binary.input p s).length := by
  refine Nat.le_trans ?_ (letters (Weave.Counter.Small.symbols n)
    (Weave.Counter.Small.machine p) (Weave.Counter.Small.input s))
  rw [Weave.Counter.Small.input,List.length_map,Weave.Counter.compact,Weave.Counter.length]
  exact Nat.le_of_lt (Weave.Counter.fits_compact s).1

theorem twin : s.x≤(Twin.input p s).length := by
  refine Nat.le_trans ?_ (letters (Twin.symbols n) (Twin.controller p) (Twin.compact s))
  rw [Twin.compact_length]
  have := Nat.lt_two_pow_self (n:=s.x)
  have y := Nat.two_pow_pos s.y
  omega

theorem fixed : s.x≤(Fixed.input p s).length :=
  Nat.le_trans (number p s) (binary Universal.program (Universal.initial p s))

theorem small : s.x≤(Twin.Fixed.seed p s).length :=
  Nat.le_trans (number p s) (twin Universal.program (Universal.initial p s))

theorem beacon (P w : Word) : w.length≤age clock 0 P w := by
  have bound : w.length≤code P w := by
    induction w with
    | nil => exact Nat.zero_le _
    | cons b w ih => rw [code,List.length_cons];omega
  rw [age,Nat.mul_zero,Nat.pow_zero,Nat.one_mul]
  omega

theorem queue (p : CTS.Program) (w : Word) : w.length≤Queue.stamp p w := by
  have bound : w.length≤Queue.body w := by
    induction w with
    | nil => exact Nat.zero_le _
    | cons b w ih => rw [Queue.body,List.length_cons];omega
  have pos := (Queue.panel p).e.positive (Queue.panel p).i
  rw [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul]
  have a : Queue.body w+1≤(Queue.panel p).P*(Queue.body w+1) := Nat.le_mul_of_pos_left _ pos
  omega

theorem span (P w : Word) :
    w.length≤(TrackSignal.Span.clock P).P*Queue.Binary.age 0 w := by
  have bound : w.length≤Queue.Binary.body w := by
    induction w with
    | nil => exact Nat.zero_le _
    | cons b w ih => rw [Queue.Binary.body,List.length_cons];omega
  refine Nat.le_trans ?_ (Nat.le_mul_of_pos_left _ (TrackSignal.Span.clock P).positive)
  rw [Queue.Binary.age,Nat.pow_zero,Nat.one_mul]
  omega

end Rule30.TrackBeacon.Extent
