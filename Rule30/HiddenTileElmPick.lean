import Rule30.HiddenTileOakTriple

/-! A common short launcher. The raw zero and one releases are
routed to opposite directions on the same period-101 field.
The two high boundaries are completely open beyond 4 and 16 cells. -/
namespace Rule30.HiddenTile.Elm
open Rotor.Front.Pair
open Rotor.Front
open Ruler

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

dispatchCutCertificate cold 2530873451399637622248099 224243924948381841007440702420379
  0 1 0 84 54 80 55 0 1 0 8 8200

dispatchCutCertificate hot 3684658389076457956243523545322 765154394692448712488806792357478
  0 1 0 102 55 80 56 0 1 0 8 8200

open Rotor.Front.Pair.Compass (bit stock Lane Head)
open Routing.Op (LeftEq)

def length (b : Bool) := if b then 16 else 4
def payload (b : Bool) := if b then 0xba07 else 2
def wall : Row := fun i => if i< -18 then stock 63 i else (24507:Nat).testBit (i+18).toNat
def Sent (x : Row) (b : Bool) := LeftEq x wall ∧ Strip x 0 (length b) (payload b)

private def packet (b : Bool) : Row := fun i =>
  if i<0 then wall i else (payload b).testBit i.toNat

variable {x : Row} {b : Bool} {n m k : Nat} {j : Int}

private theorem agree (h : Sent x b) (i : Int) (l : i<↑(length b)) :
    x i=packet b i := by
  rw [packet]
  split
  · exact h.1 i (by assumption)
  have g := h.2 i.toNat (by omega)
  rwa [show (0:Int)+↑i.toNat=i by omega] at g

private theorem lower (g : LeftEq x wall) (l : j≤ -18) (c : Columns m n x j)
    (e : ∀t : Fin n,∀i : Fin 2, m.testBit (2*t.val+i.val)=stock (63+t.val) (j+↑i.val)) :
    ∀u≤n,∀i<j,frame x u i=stock (63+u) i := by
  intro u le i lo
  induction u generalizing i with
  | zero => rw [origin,g _ (by omega),wall,if_pos (by omega)]
  | succ t ih =>
    have p (v : Int) (h : v<j+2) : frame x t v=stock (63+t) v := by
      by_cases b : v<j
      · exact ih (by omega) _ b
      have a := c t (by omega) (v-j).toNat (by omega)
      rw [Nat.testBit_shiftRight,e ⟨t,by omega⟩ ⟨(v-j).toNat,by omega⟩] at a
      dsimp only at a
      rwa [show j+↑(v-j).toNat=v by omega] at a
    rw [Ruler.add,Rotor.tick,p _ (by omega),p _ (by omega),p _ (by omega),
      ←Nat.add_assoc,stock.next]

private theorem low_packet : ∀i : Fin 84,packet false (-80+↑i.val)=cold_word.testBit i.val :=
  by decide +kernel

private theorem high_packet : ∀i : Fin 102,packet true (-86+↑i.val)=hot_word.testBit i.val :=
  by decide +kernel

private theorem low_edge : ∀t : Fin 54,∀i : Fin 2,
    cold_drive.testBit (2*t.val+i.val)=stock (63+t.val) (-80+↑i.val) := by decide +kernel

private theorem high_edge : ∀t : Fin 55,∀i : Fin 2,
    hot_drive.testBit (2*t.val+i.val)=stock (63+t.val) (-86+↑i.val) := by decide +kernel

theorem Sent.right (h : Sent x false) : Lane .right (frame x 54) (63+54) (-80) := by
  have a : Mark cold_q0 84 cold_word x (-80) := by
    refine ⟨?_,⟨0,by decide,fun _ q => False.elim (Nat.not_lt_zero _ q)⟩⟩
    intro i l
    rw [Elm.agree h _ (by change (-80:Int)+↑i<↑(4:Nat);omega)]
    exact low_packet ⟨i,l⟩
  obtain ⟨z,c⟩ := cold x (-80) a
  refine ⟨by unfold Compass.Aligned;decide,⟨?_,⟨0,by decide,fun _ q => False.elim (Nat.not_lt_zero _ q)⟩⟩,?_⟩
  · intro i hi
    change i<5 at hi
    exact (z.1 i (by omega)).trans
      ((by decide +kernel : ∀ r : Fin 5,(evolve cold_word 54).testBit r.val=
        (17:Nat).testBit r.val) ⟨i,hi⟩)
  intro i hi
  simp only [Bool.false_and,Bool.xor_false]
  exact lower h.1 (by decide) c low_edge 54 (by decide) i hi

theorem Sent.left (h : Sent x true) : Lane .left (frame x 55) (63+55) (-86) := by
  have a : Mark hot_q0 102 hot_word x (-86) := by
    refine ⟨?_,⟨0,by decide,fun _ q => False.elim (Nat.not_lt_zero _ q)⟩⟩
    intro i l
    rw [Elm.agree h _ (by change (-86:Int)+↑i<↑(16:Nat);omega)]
    exact high_packet ⟨i,l⟩
  obtain ⟨z,c⟩ := hot x (-86) a
  refine ⟨by unfold Compass.Aligned;decide,⟨?_,⟨6,by decide,?_⟩⟩,?_⟩
  · intro i hi
    change i<25 at hi
    exact (z.1 i (by omega)).trans
      ((by decide +kernel : ∀ r : Fin 25,(evolve hot_word 55).testBit r.val=
        (20123965:Nat).testBit r.val) ⟨i,hi⟩)
  · intro i hi
    change i<6 at hi
    change frame x 55 (-86+↑(25:Nat)+↑i)=_
    rw [show (-86:Int)+↑(25:Nat)+↑i= -86+↑(25+i:Nat) by omega,z.1 _ (by omega)]
    exact (by decide +kernel : ∀ r : Fin 6,(evolve hot_word 55).testBit (25+r.val)=
      (39:Nat).testBit r.val) ⟨i,hi⟩
  intro i hi
  simp only [Bool.false_and,Bool.xor_false]
  exact lower h.1 (by decide) c high_edge 55 (by decide) i hi

end Rule30.HiddenTile.Elm
