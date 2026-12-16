import Rule30.PentaTollEastQuartetCore

namespace Rule30.Penta.Toll.East.Quartet
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

/-! During each ten-tick rightward leg the fourth site also
stays at stock through tick nine. This frees one additional
bit of the receiver face. -/
open Rotor.Front.Pair.Compass (bit Lane Leg Aligned)
open Plan.Packed (pack pack_lt pack_bit join)

set_option maxHeartbeats 4000000 in
private theorem edgeTable : ∀z : Fin 256,∀u : Fin 10,
    (Packet.evolve (join 1 14 9043 z.val) u.val).testBit 3=bit (84+11*u.val) := by
  decide +kernel

variable {x : Row} {t : Nat} {b : Int}

theorem fourth (h : Lane .right x t b) {u : Nat} (lu : u<10) :
    Ruler.frame x u (b-9+3)=Rotor.Front.Pair.Compass.stock (t+u) (b-9+3) := by
  have c := Leg.entry (l:=.stayRight) h
  have a : Packet.Has x (b-9) 14 9043 := fun i l => (c.1 i l).symm
  let high := fun i : Nat => x (b-9+↑(14:Nat)+↑i)
  have e : Packet.Has x (b-9+↑(14:Nat)) 8 (pack high 8) :=
    fun i l => by simp [pack_bit,l,high]
  have f := (a.append e).after (m:=4) u (by omega) 3 (by decide)
  have g := edgeTable ⟨_,pack_lt high 8⟩ ⟨u,lu⟩
  have q := h.1
  dsimp only at g
  unfold Aligned at q
  change _=90 at q
  rw [Ruler.frame,show b-9+3+↑u=b-9+↑u+↑(3:Nat) by omega,←f,g,Rotor.Front.Pair.Compass.stock]
  apply bit.same
  omega


open Holly.Home (rail low gap tick Trigger)
variable {n : Nat}

theorem safe (h : Trigger x 0) (l : 40≤n) (a : t<Holly.Home.date n) :
    Ruler.frame x t (rail n)=Rotor.Front.Pair.Compass.stock (99+t) (rail n) := by
  by_cases v : t<351
  · rw [←Rotor.Front.Pair.Compass.DoubleTape.phase,Ruler.frame,Ruler.frame]
    apply light_cone
    intro k _ z
    rw [h.1 _ (by unfold rail at z;omega),low,if_pos (by unfold rail at z;omega)]
  have u : Lane .right (Ruler.frame x 351) (99+351) (-407-3) := h.begins
  let k := n-1
  have b : (-407:Int)-3-9*k-9+3=rail n := by unfold rail k;omega
  by_cases e : t<351+10*k
  · have p := Ivy.secure u k (t-351) (by omega) (rail n) (by omega)
    rwa [←Ruler.add,show 351+(t-351)=t by omega,Nat.add_assoc,show 351+(t-351)=t by omega] at p
  have p := fourth (u.right k).1 (u:=t-(351+10*k)) (by unfold Holly.Home.date at a;unfold k;omega)
  rwa [←Ruler.add,←Ruler.add,b,Nat.add_assoc 99,
    Nat.add_assoc 99,←Nat.add_assoc 351,show 351+10*k+(t-(351+10*k))=t by omega] at p

end Rule30.Penta.Toll.East.Quartet
