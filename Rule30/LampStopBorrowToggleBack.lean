import Rule30.LampStopBorrowToggleRun
import Rule30.HiddenTileRelayPulse

/-! The two possible words on the second leg of toggle force a
particular nine-cell neighborhood two ticks earlier. Recover it
backwards from the output, allowing every eastern boundary bit. -/
namespace Rule30.LampStop.Borrow.Toggle
open HiddenTile (Strip)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600

namespace Contact
abbrev Border := Bool × Bool

def back (w : Nat → Bool) (a : Border) : Nat → Border
  | 0 => a
  | n+1 => let y := back w a n; (localRule (w n) y.1 y.2,y.1)

def earlier (w : Nat → Bool) (a : Border) (n : Nat) := (back w a (n+1)).1
def sides (x : Row) (j : Int) : Border := (x j,x (j+1))

variable {x : Row} {w : Nat → Bool} {s : Bool} {j : Int}

theorem previous (h : ∀i : Nat,i<13 → Rule30.step x (j-↑i)=w i) (n : Nat) (l : n≤13) :
    back w (sides x j) n=sides x (j-↑n) := by
  induction n with
  | zero => simp [back]
  | succ n ih =>
    rw [back,ih (by omega),←h n (by omega),show j-↑(n+1)=j-↑n-1 by omega]
    simp only [sides,Rule30.step,localRule,Int.sub_add_cancel,Bool.xor_assoc,
      Bool.xor_self,Bool.xor_false]

theorem digit (h : ∀i : Nat,i<13 → Rule30.step x (j-↑i)=w i) (n : Nat) (l : n<13) :
    x (j-1-↑n)=earlier w (sides x j) n := by
  rw [earlier,previous h _ (by omega),show j-1-↑n=j-↑(n+1) by omega]
  rfl

def finalBit (s : Bool) (i : Nat) := (pulse true s 1).bits.testBit (23-i)
def prior (s : Bool) (a b : Border) (i : Nat) :=
  earlier (earlier (finalBit s) a) b (12-i)

theorem known (h : Strip (run x 2) (-23) 24 (pulse true s 1).bits) (i : Nat) (l : i<9) :
    x (-14+↑i)=prior s (sides (Rule30.step x) 0) (sides x (-1)) i := by
  have u : ∀k : Nat,k<13 → Rule30.step (Rule30.step x) (0-↑k)=finalBit s k := by
    intro k g
    exact near (w:=pulse true s 1) h (by omega) (by omega) |>.trans
      (by rw [finalBit,show (0-↑k+23:Int).toNat=23-k by omega])
  have r : ∀k : Nat,k<13 → Rule30.step x (-1-↑k)=earlier (finalBit s)
      (sides (Rule30.step x) 0) k := by
    intro k e
    exact digit u k e
  rw [prior,←digit r (12-i) (by omega),show -14+↑i=(-1:Int)-1-↑(12-i:Nat) by omega]

def pattern (s z : Bool) (i : Nat) : Bool :=
  match i with
  | 0 | 1 | 2 | 6 => true
  | 4 => s
  | 7 => z
  | 8 => !z
  | _ => false

set_option maxHeartbeats 24000000 in
theorem force : ∀s a b,∀i : Fin 9,
    prior s a b i.val=pattern s (prior s a b 7) i.val := by
  intro s ⟨a,b⟩ ⟨c,d⟩
  exact (by decide +kernel : ∀s a b c d,∀i : Fin 9,
    prior s (a,b) (c,d) i.val=pattern s (prior s (a,b) (c,d) 7) i.val) s a b c d

theorem forced (h : Strip (run x 2) (-23) 24 (pulse true s 1).bits) :
    ∀i : Nat,i<9 → x (-14+↑i)=pattern s (x (-7)) i := by
  intro i l
  rw [known h i l,show x (-7)=prior s (sides (Rule30.step x) 0) (sides x (-1)) 7 from
    known h 7 (by decide)]
  exact force _ _ _ ⟨i,l⟩

theorem bit (h : Strip (run x 2) (-23) 24 (pulse true s 1).bits) : x (-10)=s :=
  forced h 4 (by decide)
end Contact
end Rule30.LampStop.Borrow.Toggle
