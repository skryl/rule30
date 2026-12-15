import Rule30.ForwardLoomPairHistory

/-! Diagnostic only. At the start of a raw swap, flipping the one
physical site that indicates C exchanges B and C for the purpose of
that swap. Every subsequent operation runs on an ordinary register. -/
namespace Rule30.ForwardLoom.PairRead
open Rotor.Front.Pair.Compass.Queue.Flare
open Switch (State Tape Packet Op)
open Toggle (atSite)
open Center.Reverse (word short)

variable {x : Row} {b : State} {n : Nat}

def other : State → State
  | .first => .first
  | .second => .third
  | .third => .second

private def route : State → Nat
  | .second => 0x24000001fffffffff
  | _ => 0x8f0cc9e3c33278f0ccf

theorem changed (x : Row) (a : Int) :
    word (Copy.flip x (a+2)) a 10=word x a 10 ^^^ 4 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,show 4=2^2 by decide,Nat.testBit_two_pow]
  by_cases e : i<10
  · rw [Center.word_bit _ _ e,Copy.flip,Center.word_bit _ _ e]
    by_cases k : i=2
    · subst i;simp
    simp [show a+↑i≠a+2 by omega,show 2≠i by omega]
  have q := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 10≤i by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) q),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) q)]
  simp [show 2≠i by omega]

theorem altered (h : Packet x (n+3) b) (e : b≠.first) :
    let y := Switch.key .swap (atSite (n+3)) (Copy.flip x (atSite (n+3)+2))
    Packet (run y 78) n (Op.swap.act (other b)) ∧
      Switch.Clear y (atSite n) 78 := by
  dsimp only
  apply Switch.execute (w:=10) (f:=route b) (by decide) (by cases b <;> decide +kernel)
  have d : Switch.drift (route b) 78=39 := by cases b <;> decide +kernel
  rw [show atSite n+Switch.drift (route b) 78=atSite (n+3) by dsimp [atSite,site];omega]
  constructor
  · intro i hi
    rw [Switch.key,if_pos (by rw [Op.size];omega),Switch.plate]
    apply same
    dsimp [Switch.phaseAt]
    omega
  have f := Switch.keyWord .swap (atSite (n+3)) (Copy.flip x (atSite (n+3)+2))
  rw [Op.size,Int.natCast_zero,Int.sub_zero,show Op.swap.width=10 from rfl,changed] at f
  rw [f]
  have p := h.read
  cases b
  · exact False.elim (e rfl)
  · rw [Switch.Holds] at p
    rw [p];decide +kernel
  rw [Switch.Holds] at p
  rw [p];decide +kernel

theorem moved {w : Tape} (h : Packet x (Switch.front n (.swap::w)) b) (e : b≠.first) :
    let y := Copy.flip (Switch.load n (.swap::w) x) (atSite (Switch.front n (.swap::w))+2)
    Packet (run y (78*(List.length w+1))) n ((Op.swap::w).foldl Switch.act (other b)) := by
  have eq : Copy.flip (Switch.load n (.swap::w) x) (atSite (Switch.front n (.swap::w))+2)=
      Switch.load n (.swap::w) (Copy.flip x (atSite (Switch.front n (.swap::w))+2)) := by
    funext i
    simp only [Copy.flip,Switch.load,Switch.fuse]
    split <;> split <;> first | rfl | omega
  dsimp only
  rw [eq,Switch.cons,Switch.decompose,Nat.mul_succ,Nat.add_comm (78*w.length) 78,run_add]
  rw [Switch.cons] at h
  have a := altered h e
  have z := Switch.install (Switch.calibrated n w) a.2
  rw [show ((78:Nat):Int)=78 by decide] at z
  rw [z]
  exact Switch.finish a.1

end Rule30.ForwardLoom.PairRead
