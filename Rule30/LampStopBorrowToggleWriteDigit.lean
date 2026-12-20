import Rule30.LampStopBorrowToggleWriteFinite

/-!
A single unary command has two additional stationary output bits on
successive ticks, before a reset can erase the incoming value. For
binary addition and subtraction one of these bits is the answer
digit. The usual register port carries the carry or borrow onward.
-/
namespace Rule30.LampStop.Borrow.Toggle.Write
open HiddenTile.Relay (play)
set_option Elab.async false

theorem early {f : Input} {s : Bool} {x : Row}
    (h : Fits x (load f s)) (n : Nat) :
    run x (96*n+31) (-11)=(value f s n ^^ (f n).launch) ∧
    run x (96*n+32) (-10)=(!(value f s n ^^ (f n).launch)) := by
  have a := read h (4*n+1)
  rw [show record f s (4*n+1)=_ from segment f s n 0,start] at a
  have u := HiddenTile.Relay.evolve a 7 5 (by decide)
  have v := HiddenTile.Relay.evolve a 8 5 (by decide)
  change run (run x (24*(4*n+1))) 7 (-11)=_ at u
  change run (run x (24*(4*n+1))) 8 (-10)=_ at v
  rw [←run_add,show 24*(4*n+1)+7=96*n+31 by omega] at u
  rw [←run_add,show 24*(4*n+1)+8=96*n+32 by omega] at v
  have z : ∀q g : Bool,
      (play (pulse q g 0).bits 7).testBit 5=(g ^^ q) ∧
      (play (pulse q g 0).bits 8).testBit 5=(!(g ^^ q)) := by decide +kernel
  exact ⟨u.trans (z _ _).1,v.trans (z _ _).2⟩

namespace Arithmetic

abbrev Digit := Bool × Bool
def op (sub : Bool) (p : Digit) : Cmd :=
  if sub then ⟨p.1 ^^ p.2, !p.1 && p.2⟩ else ⟨p.1 == p.2, p.1 && p.2⟩

def carry (x : Row) (n : Nat) := run x (288*n) (-19)
def digit (sub : Bool) (x : Row) (n : Nat) :=
  if sub then run x (288*n+127) (-11) else run x (288*n+128) (-10)

variable {v : List Op} {x : Row} {s : Bool} {n : Nat}

theorem gate (h : Fits x (Finite.install v s)) (l : n<v.length)
    {c : Cmd} (e : v[n]=.change c) :
    run x (288*n+127) (-11)=(carry x n ^^ c.launch) ∧
    run x (288*n+128) (-10)=(!(carry x n ^^ c.launch)) ∧
    carry x (n+1)=c.apply (carry x n) := by
  refine ⟨?_,?_,?_⟩
  case refine_3 =>
    rw [carry,Finite.apply h n l,e];rfl
  all_goals
    obtain ⟨a,b,_⟩ := chunk (Finite.script v) n
    have z := early (Finite.fits x v s) (3*n+1)
    rw [value,a,b,computes,show Finite.script v n=v[n] by
      rw [Finite.script,List.getElem?_eq_getElem l];rfl,e,
      first,second,show 96*(3*n+1)+31=288*n+127 by omega,
      show 96*(3*n+1)+32=288*n+128 by omega,
      show idle.apply (state (Finite.script v) s n)=state (Finite.script v) s n by
        cases state (Finite.script v) s n <;> rfl] at z
    rw [Finite.agree h (by omega),carry,Finite.raw h n (by omega)]
  case refine_1 => exact z.1
  case refine_2 => exact z.2

theorem step (h : Fits x (Finite.install v s)) (l : n<v.length)
    {p : Digit} {sub : Bool} (e : v[n]=.change (op sub p)) :
    digit sub x n=(p.1 ^^ p.2 ^^ carry x n) ∧
    carry x (n+1)=(op sub p).apply (carry x n) := by
  obtain ⟨a,b,c⟩ := gate h l e
  refine ⟨?_,c⟩
  rw [digit,a,b]
  rcases p with ⟨_|_,_|_⟩ <;> cases sub <;> cases carry x n <;> rfl

end Arithmetic
end Rule30.LampStop.Borrow.Toggle.Write
