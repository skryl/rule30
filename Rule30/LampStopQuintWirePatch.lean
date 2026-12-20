import Rule30.LampStopQuintWireLocal
import Rule30.PacketSpatial

/-!
Both inputs to the 42-tick command generator are single physical
bits in a common 73-cell window. Nothing outside the window matters
for the command or its retained register. Continuing beyond this
15-site port still requires the prepared west.
-/
namespace Rule30.LampStop.Quint.Wire
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Diagonal.Packets.Spatial (cone)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 100000000

def patch (b o : Bool) := 0x8316ca011b6163d56e+2^68*b.toNat+(!o).toNat

private theorem check : ∀b o : Bool, ∀i : Fin 73,
    face 0 (branch b) (shell 0 false o (fun _ => false)) (-72+↑i.val)=
      (patch b o).testBit i.val := by decide +kernel

variable {x y : Row} {j : Int} {b o : Bool} {a : Job}

theorem framed (h : Fits x j (face j (branch b) (shell j false o y))) :
    Strip x (j-72) 73 (patch b o) := by
  intro i l
  rw [h _ (by omega),←show face 0 (branch b) (shell 0 false o (fun _ => false))
    (-72+↑i)=(patch b o).testBit i from check b o ⟨i,l⟩,face,face]
  by_cases p : j-72+↑i<j-13
  · rw [if_pos p,if_pos (by omega)]
    have q := at_shell (x:=y) (y:=fun _ => false) (c:= -j) (j:=j) (i:=j-72+↑i) o
      (fun _ _ _ => by omega)
    rw [show j + -j=0 by omega,show j-72+↑i + -j= -72+↑i by omega] at q
    exact q
  rw [if_neg p,if_pos (by omega),if_neg (by omega),if_pos (by omega),
    show j-72+↑i-(j-13)= -72+↑i-(0-13) by omega]

theorem operand (h : Fits x j (face j (branch b) (install j a y))) :
    x (j-72)=(!a.operand) ∧ x (j-4)=b := by
  refine ⟨?_,input h⟩
  rw [install,enter] at h
  have z := framed h 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at z
  exact z.trans (by cases b <;> cases a.operand <;> decide +kernel)

theorem generate (h : Strip x (j-72) 73 (patch b o)) :
    Strip (run x 42) (j-30) 15 (pin b (b ^^ o)) := by
  let z := face j (branch b) (shell j false o (fun _ => false))
  let r : Row := fun i => if i≤j then z i else x i
  have v : Fits r j z := fun _ l => if_pos l
  have w := raw_port (launch v)
  have m := framed v
  intro i l
  have e : run x 42 (j-30+↑i)=run r 42 (j-30+↑i) := by
    have q : ∀n : Nat,n≤2*42 →
        x (j-30+↑i-↑(42:Nat)+↑n)=r (j-30+↑i-↑(42:Nat)+↑n) := by
      intro n u
      by_cases k : j-30+↑i-↑(42:Nat)+↑n≤j
      · rw [show j-30+↑i-↑(42:Nat)+↑n=j-72+↑(i+n:Nat) by omega]
        exact (h _ (by omega)).trans (m _ (by omega)).symm
      exact (if_neg k).symm
    have a := cone q
    rw [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,
      Int.sub_add_cancel] at a
    exact a
  rw [e,←show j-16-14=j-30 by omega]
  exact w i l

theorem replace (h : Strip x (j-72) 73 (patch b o)) (r e : Bool) :
    Strip (put (put x (j-72) (!e)) (j-4) r) (j-72) 73 (patch r e) := by
  intro i l
  rw [put,put,h i l]
  have z : ∀b o r e : Bool, ∀i : Fin 73,
      (if i.val=68 then r else if i.val=0 then (!e) else (patch b o).testBit i.val)=
        (patch r e).testBit i.val := by decide +kernel
  simp only [show (j-72+↑i=j-4)=(i=68) by apply propext;omega,
    show (j-72+↑i=j-72)=(i=0) by apply propext;omega]
  exact z b o r e ⟨i,l⟩

end Rule30.LampStop.Quint.Wire
