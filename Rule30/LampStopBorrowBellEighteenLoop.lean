import Rule30.LampStopBorrowBellEighteenCheck

/-!
The 18-cell body and its whole western continuation recur.
Only the first eighteen sites of the continuation are needed
to settle the body. More distant sites are covered uniformly
by the period-18 column recurrence.
-/
namespace Rule30.LampStop.Borrow.Bell.Eighteen
open Packet (Has)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 100000000

def patch (b : Bool) := if b then 0x2aa6a6ff4b0294 else 0xa46a6ff4b0294

private theorem prepared : ∀b : Bool,∀i : Fin 54,
    (patch b).testBit i.val=board b (-53+↑i.val) := by decide +kernel

private theorem round : ∀b : Bool,∀i : Fin 18,
    (Packet.evolve (patch b) 18).testBit i.val=board b (-35+↑i.val) := by decide +kernel

private theorem tip : ∀b : Bool,∀i : Fin 36,
    board b (-35+↑i.val)=slot (word b) 18 (board b) (-35+↑i.val) := by decide +kernel

theorem shift (v : Pair) (n : Nat) : seek v (n+1)=left (seek v n) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [seek,ih,←seek]

def bit (n t : Nat) := (seek seed n).1.testBit (t%18)

theorem step_bit (n t : Nat) :
    localRule (bit (n+2) t) (bit (n+1) t) (bit n t)=bit (n+1) (t+1) := by
  have r : bit (n+2) t = (bit (n+1) (t+1) ^^ (seek seed (n+1)).2.testBit (t%18)) := by
    unfold bit
    rw [shift seed (n+1),left]
    simp only [Nat.testBit_mod_two_pow,decide_eq_true (show t%18<18 by omega),
      Bool.true_and,Nat.testBit_xor,rotate_bit]
  have s : (seek seed (n+1)).2.testBit (t%18)=(bit (n+1) t || bit n t) := by
    unfold bit
    rw [shift,left]
    simp only [Nat.testBit_mod_two_pow,decide_eq_true (show t%18<18 by omega),
      Bool.true_and,Nat.testBit_or]
  rw [localRule,r,s]
  simp

variable {x : Row} {b : Bool}

theorem region (h : Fits x (board b)) : Has x (-53) 54 (patch b) := by
  intro i l
  rw [h _ (by omega)]
  exact prepared b ⟨i,l⟩

theorem far (h : Fits x (board b)) (t n : Nat) (l : t≤n) :
    run x t (-18-↑n)=bit n t := by
  induction t generalizing n with
  | zero =>
    rw [run,h _ (by omega),board,if_pos (by omega),stock,
      show (-18-(-18-↑n):Int).toNat=n by omega]
    rfl
  | succ t ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    rw [run,Rule30.step,show (-18-↑(n+1)-1:Int)= -18-↑(n+2) by omega,
      show (-18-↑(n+1)+1:Int)= -18-↑n by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega),step_bit]

theorem repeat18 (h : Fits x (board b)) : Fits (run x 18) (board b) := by
  intro i l
  by_cases f : i≤ -36
  · have q := far h 18 (-18-i).toNat (by omega)
    rw [board,if_pos (show i< -17 by omega)]
    rwa [show (-18-↑(-18-i).toNat:Int)=i by omega,bit,
      show 18%18=0 by decide,←stock] at q
  by_cases g : i≤ -18
  · have q := (region h).after (m:=18) 18 (by decide) (i+35).toNat (by omega)
    rw [show (-53+↑(18:Nat)+↑(i+35).toNat:Int)=i by omega] at q
    rw [←q]
    have d := round b ⟨(i+35).toNat,by omega⟩
    rwa [show (-35+↑(i+35).toNat:Int)=i by omega] at d
  let y := fun j => if j≤(0:Int) then slot (word b) 18 (board b) j else x j
  have c : Fits y (slot (word b) 18 (board b)) := fun j p=>if_pos p
  have a : ∀j≥ (-35:Int),x j=y j := by
    intro j r
    dsimp only [y]
    split
    · rename_i e
      rw [h _ e]
      have d := tip b ⟨(j+35).toNat,by omega⟩
      rwa [show (-35+↑(j+35).toNat:Int)=j by omega] at d
    rfl
  have z := Ruler.same a 18 (i-18) (by omega)
  rw [frame,frame,show (i-18+↑(18:Nat):Int)=i by omega] at z
  exact z.trans (advance (valid b) c _ l)

theorem rolling (h : Fits x (board b)) (n : Nat) : Fits (run x (18*n)) (board b) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Nat.mul_succ,run_add];exact repeat18 ih

end Rule30.LampStop.Borrow.Bell.Eighteen
