import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulseInput

/-!
Install the signed counter with one extra literal at site 10.
Site 9 is a common zero. Sites 8 and 7 keep their former roles,
and the one-tick stationary NOR is unchanged.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
open Ruler (frame)
open Packet (Has)
open LampStop.Borrow.Toggle
open HiddenTile.Relay (put)
set_option maxHeartbeats 1800000
set_option maxRecDepth 5600

def patch (z : Row) (p : Bool) := put (put z 9 false) 10 p

variable {z w : Row} {p x y v : Bool} {n : Nat}

theorem near (z : Row) (p : Bool) (i : Int) (l : i≠9) (e : i≠10) : patch z p i=z i := by
  rw [patch,put,if_neg e,put,if_neg l]

theorem distant (z : Row) (p : Bool) : Agree (frame (patch z p) 1) (frame z 1) 11 :=
  (show Agree (patch z p) z 11 from fun i l=>near z p i (by omega) (by omega)).front _

theorem quiet (h : Contact.Landed z w (result x y) 1) (p : Bool) :
    Contact.Landed (patch z p) w (result x y) 1 := by
  have e (i : Int) (l : i≤7) : Rule30.run (patch z p) 1 i=Rule30.run z 1 i :=
    light_cone (fun _ _ t=>near _ _ _ (by omega) (by omega))
  have f : ∀i,i<7 → Rule30.run (patch z p) 1 i=Contact.launch w i :=
    fun _ l=>(e _ (by omega)).trans (h.west _ l)
  refine ⟨?_,f,(e _ (by decide)).trans h.data⟩
  intro t l
  rw [show t=0 by omega]
  apply quiet0
  have a := Contact.packed w 87 (by decide)
  rw [show (-120:Int)+↑(87:Nat)= -33 by decide,show Contact.patch.testBit 87=true by decide] at a
  exact (f _ (by decide)).trans a

theorem lock : ∀a b c d f g i j k : Bool,
    localRule a b c=true → localRule b c d=true → localRule c d f=true →
    localRule d f g=false → localRule f g i=false → localRule g i j=true →
    localRule i j k=false → c=false ∧ d=true := by decide +kernel

theorem forced (h : Input (frame z 1) x y (result x y) n v) : z 11=false ∧ z 12=true := by
  have a : ∀x y : Bool,∀i : Fin 7,(word x y (result x y)).testBit (5+i.val)=upper.testBit i.val :=
    by decide +kernel
  have u (i : Fin 7) : upper.testBit i.val=frame z 1 (4+↑(5+i.val:Nat)) :=
    (a x y i).symm.trans (h.1 _ (by omega))
  exact lock (z 9) (z 10) (z 11) (z 12) (z 13) (z 14) (z 15) (z 16) (z 17)
    (u 0).symm (u 1).symm (u 2).symm (u 3).symm (u 4).symm (u 5).symm (u 6).symm

theorem header : ∀p x y : Bool,
    let u := 1+2*y.toNat+4*x.toNat+16*p.toNat+64
    Packet.agree 5 (Packet.evolve u 1) (row p x y >>> 2)=true := by decide +kernel

theorem ensure (h : Input (frame z 1) x y (result x y) n v)
    (a : z 6=true) (b : z 7=y) (c : z 8=x) (p : Bool) :
    Loaded (frame (patch z p) 1) (init p x y) n v := by
  apply loadRow
  · obtain ⟨r,s⟩ := forced h
    have q : Has (patch z p) 6 7 (1+2*y.toNat+4*x.toNat+16*p.toNat+64) := by
      intro i l
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 by omega) with
        rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals
        first | rw [near _ _ _ (by decide) (by decide)]
              | skip
        try erw [a]
        try erw [b]
        try erw [c]
        try erw [r]
        try erw [s]
        cases x <;> cases y <;> cases p <;> rfl
    have v0 := (Dial.advance (b:=5) q 1 (by decide)).replace (Nat.le_refl _) (header p x y)
    intro i l
    by_cases f : i<2
    · have g : frame (patch z p) 1 (4+↑i)=frame z 1 (4+↑i) :=
        light_cone (fun _ _ e=>near _ _ _ (by omega) (by omega))
      rw [g,←h.1 _ l]
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> cases p <;> cases x <;> cases y <;> rfl
    by_cases t : i<7
    · have v1 := v0 (i-2) (by omega)
      rw [Nat.testBit_shiftRight,show 2+(i-2)=i by omega,show (6:Int)+↑(i-2)=4+↑i by omega] at v1
      exact v1
    rw [distant _ _ _ (by omega),←h.1 _ l]
    have m : ∀p x y : Bool,row p x y >>> 7=word x y (result x y) >>> 7 := by decide +kernel
    have g := congrArg (fun u : Nat=>u.testBit (i-7)) (m p x y)
    dsimp only at g
    rwa [Nat.testBit_shiftRight,Nat.testBit_shiftRight,show 7+(i-7)=i by omega] at g
  exact h.2.east (fun _ l=>distant _ _ _ (by omega))

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
