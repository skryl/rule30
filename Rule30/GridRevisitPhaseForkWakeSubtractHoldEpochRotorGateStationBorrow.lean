import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStationWrite

/-!
Both options run the ordinary four-bit subtractor forever. Changing
one initial bit selects the operand 4 or 5. On the aligned turn the
words have become 0 and 1 respectively. The borrow out of the lower
three places appears at site −1. It controls the high bit and the
fixed detector. Erasing it cancels the scheduled stationary report.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station.Borrow
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Ruler (frame)
set_option maxHeartbeats 2900000
set_option maxRecDepth 4200

def turn (m : Nat) := 16*m+4
def pulse (m : Nat) := 272*turn m+148
def input (m : Nat) (b : Bool) := board .borrow m b
def point (m : Nat) := port .borrow m
def erase (x : Row) (m : Nat) := put (run x (pulse m)) (-1) false

theorem aligned (m : Nat) : pulse m+3=date .borrow m ∧ point m+↑(pulse m)=20 := by
  unfold pulse turn point port date
  rw [delay]
  omega

theorem result (m : Nat) (b : Bool) :
    let v := (operand b).roll (turn m)
    v.value=(!b).toNat ∧ v.high=false ∧ v.low.value=(!b).toNat ∧ v.zero=b := by
  dsimp only
  have s : ((operand b).roll (turn m)).value=(!b).toNat := by
    rw [((operand b).arithmetic _).1,turn]
    cases b
    · rw [show (operand false).value=5 by decide]
      change _=1
      omega
    rw [show (operand true).value=4 by decide]
    change _=0
    omega
  refine ⟨s,?_⟩
  unfold Word.value at s
  have u : ((operand b).roll (turn m)).high=false := by
    cases h : ((operand b).roll (turn m)).high
    · rfl
    rw [h] at s
    cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false] at s <;> omega
  rw [u,Bool.toNat_false,Nat.mul_zero,Nat.zero_add] at s
  refine ⟨u,s,?_⟩
  rw [Word.zero,s]
  cases b <;> decide

variable {x : Row} {m : Nat} {b : Bool}

theorem rephase (x : Row) (m : Nat) :
    suppress (frame x (272*turn m)) (point m)=fun i=>erase x m (i+↑(pulse m)) := by
  funext i
  have h := (aligned m).2
  rw [suppress,←Ruler.add,put,erase,put,frame]
  simp only [show i=point m-21 ↔ i+↑(pulse m)= -1 by omega,pulse]

theorem read (h : Ready x (point m) .borrow b) :
    At (frame x (272*turn m)) (point m) ((operand b).roll (turn m)) ∧
    run x (pulse m) (-1)=b ∧ run x (pulse m+124) 122=b ∧
    run (erase x m) 124 122=false := by
  have a : At x (point m) (operand b) := h.2
  obtain ⟨u,_,p,q,r⟩ := a.command h.1.supply (turn m)
  obtain ⟨_,v,_,z⟩ := result m b
  have l := (aligned m).2
  change frame _ 148 _=((operand b).roll (turn m)).zero at p
  change frame _ 272 _=(_ ^^ ((operand b).roll (turn m)).zero) at q
  rw [z,←Ruler.add,frame,show 272*turn m+148=pulse m by rfl,
    show point m-21+↑(pulse m)= -1 by omega] at p
  rw [z,v,Bool.false_xor,←Ruler.add,frame,show 272*turn m+272=pulse m+124 by unfold pulse;omega,
    show point m-22+↑(pulse m+124:Nat)=122 by omega] at q
  rw [rephase,v,frame,Stream.shift,show point m-22+↑(124:Nat)+↑(pulse m)=122 by omega] at r
  exact ⟨u,p,q,r⟩

theorem trigger (m : Nat) (b : Bool) :
    detector.eventually (input m b) ↔
      ((operand b).roll (turn m)).low.value=0 ∧ run (input m b) (pulse m) (-1)=true ∧
      run (input m b) (pulse m+124) 122=true := by
  have h : Ready (input m b) (point m) .borrow b := prepared _ _ _
  rw [(read h).2.1,(read h).2.2.1,(result m b).2.2.1,input,alarm]
  cases b <;> decide

theorem cancel (h : Ready x (point m) .borrow true) :
    ¬detector.fires (run (erase x m) 3) := by
  have a : At x (point m) (operand true) := h.2
  have e : ((operand true).roll (turn m)).value=0 := (result m true).1
  have v := (a.decisive h.1.supply _ e).2.2.2.2.1 3
  rw [rephase] at v
  rw [fires]
  intro p
  apply v
  intro i l
  have w := (aligned m).2
  rw [frame,Stream.shift,show point m-22+↑i+↑(3:Nat)+↑(pulse m)=(0:Int)+↑(1+i:Nat) by omega]
  exact (p _ (by omega)).trans ((by decide :
    ∀q : Fin 12,marker.testBit (1+q.val)=(0x1d1:Nat).testBit q.val) ⟨i,l⟩)

theorem causal (m : Nat) :
    run (input m true) (pulse m) (-1)=true ∧
    detector.fires (run (input m true) (pulse m+3)) ∧
    ¬detector.fires (run (erase (input m true) m) 3) ∧
    run (input m true) (pulse m+124) 122=true ∧
    run (erase (input m true) m) 124 122=false := by
  have h : Ready (input m true) (point m) .borrow true := prepared _ _ _
  rw [(aligned m).1]
  exact ⟨(read h).2.1,(first .borrow m).1,cancel h,(read h).2.2⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station.Borrow
