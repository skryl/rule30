import Rule30.CouplerStripeDockProgram
import Rule30.CouplerStripeDockFast

/-! Read six adjacent cells on every ordinary tick. Two labels
will indicate zero of the count on the first incoming message. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 4000000

open Center.Reverse (word short)
open Packet (Has)
open Plan.Packed (update)

def label (x : Row) (t : Nat) := word (run x t) (↑t-2) 6
def Hit (v : Nat) := v=18 ∨ v=23

theorem six {x : Row} {i : Int} {v : Nat} (g : Has x i 6 v) :
    word x i 6=v%64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (64:Nat)=2^6 from rfl,Nat.testBit_mod_two_pow]
  by_cases l : j<6
  · rw [Center.word_bit _ _ l,decide_eq_true l,Bool.true_and,g j l]
  rw [decide_eq_false l,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short ..) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem lateLabel (x : Row) (s d : Nat) :
    label x (14+s+d)=word (run (current x s) d) (12+↑d) 6 := by
  have g (a : Int) (n : Nat) :
      word (run (current x s) d) a n=word (run x (14+s+d)) (a+↑s) n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [word,word,actual,ih,show a+1+↑s=a+↑s+1 by omega]
  rw [label,g,show (12:Int)+↑d+↑s=↑(14+s+d:Nat)-2 by omega]

def readWord (v : Nat) := (v >>> 13)%64

theorem waiting {x : Row} {t : Nat} (h : Ready x (true,false) 0 t)
    (s : Nat) (l : 14+s≤t) :
    label x (14+s)=readWord (ticks (initial (true,false) 0) s) := by
  have g := (represents_initial (true,false) 0).later s
  rw [show 14+s=14+s+0 from rfl,lateLabel,readWord]
  apply six
  intro i u
  rw [Nat.testBit_shiftRight,g,run,h.shield _ l _ (by
    rw [Splice.position];omega),show (-1:Int)+↑(13+i:Nat)=12+↑(0:Nat)+↑i by omega]

def clean : Nat → Nat → Bool
  | _,0 => true
  | v,n+1 => ((readWord v != 18) && (readWord v != 23)) && clean (update 1 v) n

theorem split (v : Nat) (t s : Nat) : ticks v (t+s)=ticks (ticks v t) s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [←Nat.add_assoc,ticks,ih,ticks]

private theorem ok {v n : Nat} (h : clean v n=true) (j : Nat) (l : j<n) :
    ¬Hit (readWord (ticks v j)) := by
  induction n generalizing v j with
  | zero => omega
  | succ n ih =>
    rw [clean,Bool.and_eq_true] at h
    cases j with
    | zero => simpa [Hit,ticks] using h.1
    | succ j =>
      rw [Nat.add_comm,split]
      exact ih h.2 _ (by omega)

theorem forbidden (j : Nat) :
    ¬Hit (readWord (ticks (initial (true,false) 0) j)) := by
  have a : initial (true,false) 0=0x22d45c6 := by decide +kernel
  rw [a]
  have b : ticks 0x22d45c6 2048=0x22d45c6 := by decide +kernel
  have c : clean 0x22d45c6 2048=true := by decide +kernel
  induction j using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n<2048
    · exact ok c _ l
    rw [show n=2048+(n-2048) by omega,split,b]
    exact ih _ (by omega)

end Rule30.WriteChain.Dock
