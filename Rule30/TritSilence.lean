import Rule30.TritWire
namespace Rule30.TritLatch
open Packet Plan.Packed

private def detects (a : Nat) :=
  let v := (a >>> 2) &&& (a >>> 4) &&& (a >>> 6) &&& (a >>> 7)
  let u := a ||| (a >>> 1) ||| (a >>> 3) ||| (a >>> 5)
  v &&& ones 326 &&& (u ^^^ ones 326)

private def absent (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => detects a == 0 && absent (update 1 a) n

def triple (a b c : Fin 3) := trit.prepend a (trit.prepend b (trit.command c))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem quietOK : ∀ a b c : Fin 3, absent (triple a b c) 216=true := by
  decide +kernel

variable {x y : Row} {j : Int} {a b n k r d i : Nat}

private theorem absent_ok (v : absent a k=true) (ht : r<k) :
    detects (evolve a r)=0 := by
  induction k generalizing r a with
  | zero => omega
  | succ k ih =>
    rw [absent,Bool.and_eq_true,beq_iff_eq] at v
    cases r with
    | zero => exact v.1
    | succ r => exact ih (r:=r) v.2 (by omega)

private theorem occupied (hi : i<326) (m : ∀ k<8, a.testBit (i+k)=(0xd4:Nat).testBit k) :
    (detects a).testBit i=true := by
  have fst : a.testBit i=false := m 0 (by decide)
  simp only [detects,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftRight,ones_bit,decide_eq_true hi,fst,
    Nat.add_comm 1 i,Nat.add_comm 2 i,Nat.add_comm 3 i,Nat.add_comm 4 i,
    Nat.add_comm 5 i,Nat.add_comm 6 i,Nat.add_comm 7 i,
    m 1 (by decide),m 2 (by decide),m 3 (by decide),m 4 (by decide),
    m 5 (by decide),m 6 (by decide),m 7 (by decide)]
  rfl

theorem clear_triple {a b c : Fin 3} (h : Has x j n (triple a b c))
    (ht : r<216) (hi : i<326) (fit : i+8+2*r≤n) (atSite : j+r+i= -6) :
    Clear (run x r) (-6) := by
  intro y eq f
  have u := h.after (m:=i+8) r fit
  have v := occupied (a:=evolve (triple a b c) r) hi (by
    intro k hk
    rw [u _ (by omega),pulse_bit f k hk,eq _ (by omega)]
    congr 1
    omega)
  rw [absent_ok (quietOK a b c) ht] at v
  simp at v

theorem before_three (p : Latched.Program (run x 3) linker) : ¬pulse.fires x := by
  intro hit
  have v : Has x (-6) 8 0xd4 := pulse_bit hit
  have u := v.after (m:=2) 3 (by decide)
  have c : run x 3 (-2)=true := (u 1 (by decide)).symm.trans (by decide +kernel)
  have d : run x 3 (-2)=false := (p 2).trans (by decide +kernel)
  exact Bool.false_ne_true (d.symm.trans c)

end Rule30.TritLatch
