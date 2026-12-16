import Rule30.PentaTollEastStrikePortSource

namespace Rule30.Penta.Toll.East.StrikePort
open HiddenTile
open ForwardLoom.B75
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
open Plan.Packed (join)
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

/-! A single west and blank eastern tail work for every
finite input. Obtain a periodic presentation from the first two
returns to the original Strike stock. -/

open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines Determined)

def row (a : Register) (w : List Bool) : Row := fun j =>
  if j<0 then west j else if j<8 then (Two.Feedback.Five.packet a).testBit j.toNat
  else w[(j-8).toNat]?.getD false

theorem seed (a : Register) (w : List Bool) : Two.Feedback.Five.Held (row a w) west a := by
  constructor
  · intro j l;rw [row,if_pos l]
  intro j l
  simp only [row,Int.zero_add,if_neg (by omega : ¬(j:Int)<0),if_pos (by omega : (j:Int)<8),
    Int.toNat_ofNat]

def encoding (a : Register) (n k : Nat) : Encoding :=
  let base := fun m => Diagonal.Packets.Spatial.encode (row 0 []) n k (8+m) (row a)
  {base 0 with data := fun w => (base w.length).data w}

def install (a : Register) := encoding a 1118113 2236226

theorem determined : Determined (row 0 []) (-1-↑(1118113:Nat)) 2236226 := by
  apply determines (d:=524288) (s:=593825) (t:=1118113) (by omega) (by omega)
  intro j l
  have b := (delivered (seed 0 [])).2.2
  have a := b.pass.base (j+↑(1118113:Nat)) (by omega)
  have c := b.base (j+↑(1118113:Nat)) (by omega)
  rw [←run_add] at a
  rw [right,right,show j+↑(524288:Nat)+↑(593825:Nat)=j+↑(1118113:Nat) by omega]
  exact a.trans c.symm

theorem encoded {n k : Nat} (h : Determined (row 0 []) (-1-↑n) k)
    (a : Register) (u : List Bool) :
    (encoding a n k).row u=row a u := by
  apply h.encoded (m:=8+u.length) (f:=row a)
  · intro j l
    rw [row,row,if_pos l,if_pos l]
  intro j l
  rw [row,if_neg (by omega),if_neg (by omega),List.getElem?_eq_none (by omega)]
  rfl

theorem built (a : Register) (u : List Bool) :
    (install a).row u=row a u := encoded determined a u

theorem unedited (a : Register) (u : List Bool) :
    let x := (install a).row u
    run x 69537 5=run x 69108 168 ∧ run x 69556 (-8)=run x 69108 168 ∧
    Strike.Base (run x 593825) 1 ∧
    ∀t, Strike.alarm.fires (run x (69537+t)) ↔ t=978 ∧ run x 69108 168=true := by
  rw [built]
  obtain ⟨b,p,r⟩ := delivered (seed a u)
  exact ⟨b,p,r,report (seed a u)⟩

end Rule30.Penta.Toll.East.StrikePort
