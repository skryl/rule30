import Rule30.TrackQuorumTaps

/-! Supplying an unobserved neighbor from a single raw column.
The initial register contains only the eastern header, which is
fixed by the table. Each update computes one further Rule 30 step
of this half-line. The external register grows with time. -/
namespace Rule30.TrackQuorum.Bank
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def flux (u : Nat) := u ^^^ ((u >>> 1) ||| (u >>> 2))

def put (b : Bool) (u : Nat) := b.toNat ||| (u <<< 1)

def update (b : Bool) (u : Nat) := flux (put b u)

def capsule (p : CTS.Program) := Watched.pack (Queue.data p ++ [true])

def initial (p : CTS.Program) := flux (capsule p)

theorem fluxBit (u i : Nat) :
    (flux u).testBit i=localRule (u.testBit i) (u.testBit (i+1)) (u.testBit (i+2)) := by
  rw [flux,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    Nat.add_comm 1,Nat.add_comm 2,localRule]

theorem head (b : Bool) (u : Nat) : (put b u).testBit 0=b := by
  cases b <;> simp [put,Nat.testBit_or,Nat.testBit_shiftLeft]

theorem next (b : Bool) (u i : Nat) : (put b u).testBit (i+1)=u.testBit i := by
  have l : b.toNat<2^(i+1) := by
    have := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤i+1 by omega)
    cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  rw [put,Nat.testBit_or,Nat.testBit_lt_two_pow l,Bool.false_or,Nat.testBit_shiftLeft,
    decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel]

theorem capsuleBit (p : CTS.Program) (i : Nat) :
    (capsule p).testBit i=(Queue.panel p).e.seed (i+1) := by
  let w := Queue.data p
  change (Watched.pack (w++[true])).testBit i=
    HeadSplit.header w.length (Watched.pack w) (i+1)
  rw [HeadSplit.header]
  by_cases l : i<w.length
  · rw [if_neg (by omega),if_pos (by omega),Watched.pack_bit,Watched.pack_bit,
      List.getElem?_append_left l,show ((i:Int)+1-1).toNat=i by omega]
  by_cases b : i=w.length
  · rw [b,if_pos (.inr rfl)]
    exact (Watched.terminated w).1
  rw [if_neg (by omega),if_neg (by omega)]
  exact (Watched.terminated w).2 i (by omega)

theorem reset (p : CTS.Program) (w : Word) (i : Nat) :
    ((Queue.code p).row w) (i+1)=Ruler.frame (Queue.panel p).e.seed 1 (i+1) := by
  have v := TrackQuorum.bound p 0
  have q := (Queue.panel p).periodic 0 0 (Queue.launch 0 w) (i+1) (by omega)
  rw [Nat.pow_zero,Nat.one_mul,Nat.zero_add,(Queue.panel p).fromSeed 0,
    Nat.mul_zero,Nat.zero_add] at q
  rw [Queue.encoded,Queue.install,Queue.Panel.deck]
  exact q

theorem start (p : CTS.Program) (w : Word) (i : Nat) :
    (initial p).testBit i=((Queue.code p).row w) (i+1) := by
  rw [reset p w i,initial,fluxBit,capsuleBit,capsuleBit,capsuleBit,
    Ruler.frame,run,step,run,Int.natCast_one,Int.add_sub_cancel,Int.natCast_add,
    Int.natCast_one,Int.natCast_add,show (i:Int)+↑(2:Nat)+1=i+1+1+1 by omega]

theorem stepBit (y : Row) (j : Int) (u : Nat)
    (a : ∀i : Nat,u.testBit i=y (j+i+1)) (i : Nat) :
    (update (y j) u).testBit i=step y (j+i+1) := by
  have cell (r : Nat) : (put (y j) u).testBit r=y (j+r) := by
    cases r with
    | zero => rw [head,Int.natCast_zero,Int.add_zero]
    | succ r => rw [next,a,Int.natCast_add,Int.natCast_one,Int.add_assoc]
  rw [update,fluxBit,cell,cell,cell,step,Int.add_sub_cancel,
    show j+↑(i+1:Nat)=j+i+1 by omega,show j+↑(i+2:Nat)=j+i+1+1 by omega]

end Rule30.TrackQuorum.Bank
