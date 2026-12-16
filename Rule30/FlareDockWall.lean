import Rule30.FlareInterceptContact

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

open Center.Reverse (word)

def index (m : Nat) := 9+22*slot m
def edge (m : Nat) := gate (index m)
def shore (m : Nat) : Row := fun i =>
  if i<edge m then bare i
  else if i<edge m+8 then (176:Nat).testBit (i-edge m).toNat else false
def launch (m : Nat) (v : Bool) : Row :=
  fun i => if i=point (slot m) then v else shore m i

variable (m : Nat)

theorem distance : edge m=point (slot m)+102 := by
  unfold edge index gate point base;omega

theorem shield : Socket (shore m) (index m) ∧ shore m (Flare.terminal (index m))=true := by
  have e : ∀ j : Nat,j<8 → shore m (edge m+↑j)=(176:Nat).testBit j := by
    intro j l
    rw [shore,if_neg (by omega),if_pos (by omega),show (edge m+↑j-edge m).toNat=j by omega]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j l
    rw [shore,if_pos (show j<edge m from l),Mill.Socket.bare]
    exact same (by unfold gate index;omega)
  · change word (shore m) (edge m) 7=48
    have p : Packet.Has (shore m) (edge m) 7 176 :=
      fun i l => (e i (by omega)).symm
    rw [Cut.packedWord p]
  exact (e 7 (by decide)).trans (by decide)

theorem shoreEq : launch m false=shore m := by
  funext i
  rw [launch]
  split
  · subst i
    rw [shore,if_pos (by rw [distance];omega),level]
  rfl

theorem westOf (t : Nat) {i : Int} (l : i<edge m) :
    run (launch m false) t i=bit (38+i+39*↑t) := by
  rw [shoreEq]
  obtain ⟨q,p⟩ := shield m
  rw [(q.protected p t).1 i l]
  exact same (by unfold gate index;omega)

/-- At phase one every permissible boundary has bit five clear.
The uninterrupted clock at the same site has it set. -/
theorem boundary (j : Nat) :
    run (launch m false) (tickAt j+1) (edge m+5)=false := by
  rw [shoreEq]
  obtain ⟨q,p⟩ := shield m
  have h := (q.protected p (tickAt j+1)).2
  rw [show (tickAt j+1)%11=1 by unfold tickAt;omega] at h
  have z : ∀ v : Fin 512,(Flare.shield 1).testBit v.val=true → v.val.testBit 5=false :=
    by decide +kernel
  exact (Center.word_bit _ _ (by decide : 5<9)).symm.trans
    (z ⟨word (run (shore m) (tickAt j+1)) (edge m) 9,
      Center.Reverse.short ..⟩ h)

theorem sameUntil (v : Bool) (i : Int) (l : i<edge m) :
    launch m v i=seed m v i := by
  rw [launch,seed,board,shore,if_pos l]

theorem high : Station (launch m true) (slot m) := by
  intro a l
  rw [sameUntil m _ _ (by rw [distance];unfold point;omega)]
  exact armed _ _ l

theorem beginHigh : Arrival (launch m true) (slot m) := by
  refine ⟨?_,if_pos rfl⟩
  intro i l
  rw [sameUntil m _ _ (by rw [distance];omega)]
  exact (west _).1 i l

theorem packetAt (j : Nat) (l : j≤slot m) :
    Arrival (run (launch m true) (tickAt j)) (slot m-j) :=
  moves (high m) (beginHigh m) l

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
