import Rule30.MotorEchoProfile

/-! The left and right counter states feed the same last-tick
interface. The two rays have nine common samples. The next sample
determines the permanent stationary result. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
open Ruler (frame)
open Rotor.Front.Pair
open Packet (Has evolve)
open Signal (heard)

def code (b : Bool) : Nat := if b then 0x89ee6 else 0x8eae6

private theorem code_bits (b : Bool) (i : Fin 21) :
    (code b).testBit i.val=
      if i.val<7 then Compass.stock 0 (↑i.val-7)
      else if b then Compass.Form.left.word.testBit (i.val-7)
      else Compass.stock 0 (↑i.val-7) := by
  cases b <;> decide +revert +kernel

private theorem clocks : ∀ u : Fin 9, ∀ i : Fin 2, ∀ b : Bool,
    (evolve (code b) u.val).testBit i.val=Compass.stock u.val (↑i.val-7) := by
  decide +kernel

private theorem landing : ∀ b : Bool,
    (evolve (code b) 9).testBit 0=false ∧
    (evolve (code b) 9).testBit 1=(!b) ∧
    ((evolve (code b) 9).testBit 1 || (evolve (code b) 9).testBit 2)=true := by
  decide +kernel

variable (p : Program) (n c : Nat)

theorem entry (off : p n=false) :
    Has (lastRow p n 8 9 c) (port n 9+1) 21 (code (decide (Compass.count p c n=0))) := by
  have h := active p c n
  intro i hi
  rw [code_bits _ ⟨i,hi⟩,show port n 9+1+↑i=port n 9+↑(8:Nat)+(↑i-7) by omega,
    record p n 8 9 c _ (by omega)]
  dsimp only
  split
  · rename_i low
    have a := h.2 (6-i)
    rw [show (-1:Int)-↑(6-i:Nat)=↑i-7 by omega,Compass.material,
      if_pos (by omega),Compass.card,off,Bool.false_and,Bool.xor_false,
      show (-1:Int)-↑(6-i:Nat)=↑i-7 by omega] at a
    exact a.symm
  rename_i high
  by_cases e : Compass.count p c n=0
  · rw [if_pos (decide_eq_true e)]
    have q := h.1
    rw [e] at q
    have z := q.2.1 (i-7) (by change i-7<25;omega)
    rw [show Compass.gap 0+↑(i-7:Nat)=↑i-7 by unfold Compass.gap;omega] at z
    exact z.symm
  rw [if_neg (by simpa using e)]
  exact (h.1.1 _ (by omega) (by rw [Compass.gap,if_neg e];omega)).symm

private theorem tap {x : Row} {j : Int} {b : Bool} (h : Has x (j+1) 21 (code b))
    (u : Nat) (lt : u≤9) (i : Nat) (hi : i<3) :
    frame x u (j+1+↑i)=(evolve (code b) u).testBit i := by
  rw [frame,show j+1+↑i+↑u=j+1+↑u+↑i by omega]
  exact ((h.after u (m:=3) (by omega)) i hi).symm

theorem zero_drive (off : p n=false) :
    Drive (lastRow p n 8 9 c) (clock n 8 9) (port n 9) 9 (decide (Compass.count p c n=0)) := by
  have h := entry p n c off
  constructor
  · intro u hu i lo hi
    let k := (i-port n 9-1).toNat
    have small : k<2 := by unfold k;omega
    have e := tap h u (by omega) k (by omega)
    rw [show port n 9+1+↑k=i by unfold k;omega,clocks ⟨u,hu⟩ ⟨k,small⟩] at e
    rw [e,show i=port n 9+↑(8:Nat)+(↑k-7) by unfold k;omega,clock_phase]
  · have e := tap h 9 (by decide) 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at e
    exact e.trans (landing _).1
  · rw [show port n 9+2=port n 9+1+↑(1:Nat) by omega,tap h _ (by decide) _ (by decide)]
    exact (landing _).2.1
  · rw [show port n 9+2=port n 9+1+↑(1:Nat) by omega,
      show port n 9+3=port n 9+1+↑(2:Nat) by omega,tap h _ (by decide) _ (by decide),
      tap h _ (by decide) _ (by decide)]
    exact (landing _).2.2
  rw [show port n 9+1=port n 9+↑(8:Nat)+(-7) by omega,
    show port n 9+2=port n 9+↑(8:Nat)+(-6) by omega,clock_phase,clock_phase]
  decide

theorem zero_alarm (off : p n=false) :
    heard (seed p n 8 9 c) ↔ Compass.count p c n=0 := by
  rw [signal p n 8 9 c (by decide) (zero_drive p n c off),decide_eq_true_eq]

theorem zero_input (s : List Bool) :
    heard (machine.row (encode (tail s) s.length 8 9 c)) ↔
      Compass.count (tail s) c s.length=0 := by
  rw [encoded]
  exact zero_alarm _ _ _ (by rw [tail,List.getElem?_eq_none (Nat.le_refl _)];rfl)

end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
