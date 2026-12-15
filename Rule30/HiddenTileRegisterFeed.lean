import Rule30.HiddenTileRegisterCheck

namespace Rule30.HiddenTile.Register
open Ruler (frame)
open Curtain (time size port Printed pieces line entry layout shape)
open Pace Pace.Piece
open Restart (Bits)
variable {x : Row} {k t : Nat} {w : Bits}


theorem feed {J I : Int} {bs : List Piece} (h : Hot x J (bs++[middle]))
    (e : J-↑(width bs)=I+2) (q : offset bs%17=0) (f : ticks bs%17=0)
    (ht : t≤ticks bs+9) :
    frame x t (I+1)=lane false t (-1) ∧
    frame x t (I+2)=
      (if t=ticks bs+9 then false else lane false t 0) := by
  constructor
  · by_cases early : t<ticks (bs)
    · obtain ⟨j,u,r,c,b,_,g⟩ := h.slice t early
      have a := c.endOf.phase_eq (q:=t) (by omega)
      rw [b,e] at a
      have z := Balance.lowBits ⟨t%17,by omega⟩ ⟨1,by decide⟩
      dsimp only [body,lane] at z
      rw [Nat.mod_mod,clock_mod,if_pos (by decide)] at z
      rw [show I+1=I+2-↑(span middle)+↑(77:Nat) by
        change _=I+2-↑(78:Nat)+_;omega,a.1 _ (by decide)]
      exact z
    have z := lastBit h.travel (u:=t-ticks (bs)) (by omega)
    rw [←Ruler.add,Nat.add_sub_of_le (by omega : ticks (bs)≤t),e,
      show I+2-1=I+1 by omega] at z
    rw [z]
    unfold lane clock
    rw [show (t-ticks (bs))%17=t%17 by omega]
  have z : Hot x (J) (bs) := ⟨Curtain.trim h.1,h.2⟩
  have a := z.read t ht
  rw [e] at a
  rw [a]
  unfold lane clock
  rw [show (t+offset (bs))%17=t%17 by omega]


theorem near (p : Printed x (size w.length) (pieces k w)) (ht : t≤ticks (path k w)+9) :
    frame x t (port k w.length+1)=lane false t (-1) ∧
    frame x t (port k w.length+2)=
      (if t=ticks (path k w)+9 then false else lane false t 0) := by
  obtain ⟨s,e,_,q,f⟩ := dimensions k w
  rw [s] at p
  exact feed p.hot e q f ht

end Rule30.HiddenTile.Register
