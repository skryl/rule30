import Rule30.TrackSpoolSpindlePass

/-!
Initialize a finite list of 24-site commands using the left
permutativity of the moving frame. Each command uses the same
stock for both possible data values. It also restores the entire
remaining command strip at its new position.
-/
namespace Rule30.TrackSpool.Spindle.Pass
open HiddenTile (Strip)
open Ruler (frame)
set_option maxHeartbeats 4000000

abbrev Bits := Nat → Bool
def bit (u : Nat) (b : Bool) := b ^^ (Quotient.Delay.Select.advance (2*u) 14).testBit 0
def state (m : Mode) (v : Bits) : Nat → Nat
  | 0 => stock m
  | n+1 => extend (state m v n) (bit (state m v n) (v n))%2^28
def before (m : Mode) (v : Bits) (n : Nat) :=
  if n<24 then (stock m).testBit (23-n) else bit (state m v (n-24)) (v (n-24))

def bits : List Mode → Bits
  | [] => fun _ => false
  | m::ms => before m (bits ms)

def Stock (x : Row) (j : Int) (ms : List Mode) :=
  ∀n : Nat,n<24*ms.length → x (j-1-↑n)=bits ms n

theorem reset (z : Nat) (b : Bool) :
    (Quotient.Delay.Select.advance (extend z (bit z b)) 14).testBit 0=b := by
  rw [(flip _ _ _).1,bit]
  exact (by decide : ∀a b : Bool,(a ^^ (b ^^ a))=b) _ _

variable {x : Row} {j : Int} {m : Mode} {ms : List Mode} {u : Option Bool}

theorem Stock.first (s : Stock x j (m::ms)) : Strip x (j-24) 24 (stock m) := by
  intro i l
  rw [show j-24+↑i=j-1-↑(23-i:Nat) by omega,s _ (by rw [List.length_cons];omega),
    bits,before,if_pos (by omega),show 23-(23-i)=i by omega]

theorem Stock.window (s : Stock x j (m::ms)) (h : Letter x j u)
    (n : Nat) (r : n≤24*ms.length) :
    Strip x (j-24-↑n) 28 (state m (bits ms) n) := by
  induction n with
  | zero =>
    rw [Int.natCast_zero,Int.sub_zero,state]
    intro i l
    by_cases p : i<24
    · exact s.first i p
    rw [show j-24+↑i=j+↑(i-24:Nat) by omega,h.clear _ (by omega)]
    exact (by intro z;cases z <;> decide : ∀z : Mode,∀q : Fin 28,24≤q.val →
      false=(stock z).testBit q.val) m ⟨i,l⟩ (by dsimp;omega)
  | succ n ih =>
    intro i l
    rw [state,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
    cases i with
    | zero =>
      rw [low,show j-24-↑(n+1:Nat)+↑(0:Nat)=j-1-↑(24+n:Nat) by omega,
        s _ (by rw [List.length_cons];omega),bits,before,if_neg (by omega),Nat.add_sub_cancel_left]
    | succ i =>
      rw [high,show j-24-↑(n+1:Nat)+↑(i+1:Nat)=j-24-↑n+↑i by omega,ih (by omega) _ (by omega)]

theorem Stock.wide (s : Stock x j (m::ms)) (h : Letter x j u)
    (n : Nat) (r : n<24*ms.length) :
    let z := state m (bits ms) n
    Strip x (j-25-↑n) 29 (extend z (bit z (bits ms n))) := by
  intro z i l
  cases i with
  | zero =>
    rw [low,show j-25-↑n+↑(0:Nat)=j-1-↑(24+n:Nat) by omega,
      s _ (by rw [List.length_cons];omega),bits,before,if_neg (by omega),Nat.add_sub_cancel_left]
  | succ i =>
    rw [high,show j-25-↑n+↑(i+1:Nat)=j-24-↑n+↑i by omega]
    exact s.window h n (by omega) i (by omega)

theorem Stock.again (s : Stock x j (m::ms)) (h : Letter x j u) :
    Stock (frame x 14) (j-24) ms := by
  intro n r
  have g := (Quotient.Delay.Select.steps (s.wide h n r) 14) 0 (by decide)
  rw [reset,show j-25-↑n+↑(0:Nat)=j-24-1-↑n by omega] at g
  exact g

theorem Stock.send {a : Bool} (s : Stock x j (m::ms)) (h : Letter x j (now m a)) :
    Record (frame x 7) (j-14) (now m a) ∧
    Letter (frame x 14) (j-24) (after m a) ∧ Stock (frame x 14) (j-24) ms :=
  ⟨(action h s.first).1,(action h s.first).2,s.again h⟩

end Rule30.TrackSpool.Spindle.Pass
