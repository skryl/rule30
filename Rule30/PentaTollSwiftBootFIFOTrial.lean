import Rule30.PentaTollSwiftBootFIFOOrder

/-! A finite raw trial determines which returns have succeeded so
far. Every sweep of the infinite receiver has the same installation,
and the eastern word may be any finite bit string. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.FIFO
open Rule30.HiddenTile
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

def trial (trip : Bool) (m : Nat) (b : Bool) (w : List Bool) : Row := fun i =>
  if i < -↑(344+417222*m:Nat) then false
  else if i< -59 then Ring.west (build (cards trip) menu 0 (3*m)) (i+59)
  else Loop.row b w i

def Check (trip : Bool) (b : Bool) (w : List Bool) (d n : Nat) :=
  let y := trial trip (d+n-1) b w
  ∀k,k<n → seen y (d+k)=seen y (k/width trip)

theorem agrees (trip : Bool) (m : Nat) (b : Bool) (w : List Bool)
    (i : Int) (l : -↑(344+417222*m:Nat)≤i) :
    trial trip m b w i=(rig trip).row (b::w) i := by
  rw [trial,if_neg (by omega),installed,Attach.encode,Attach.row]
  split
  · rw [west]
    exact (Loop.westPins (pins (cards trip) menu 0 (3*m)) (i+59) (by omega) (by omega)).symm
  rfl

theorem finite (trip : Bool) (m : Nat) (b : Bool) (w : List Bool) (j : Nat) (l : j≤m) :
    seen (trial trip m b w) j=seen ((rig trip).row (b::w)) j :=
  cone (agrees trip m b w) _ _ (by omega)

theorem armed (trip b : Bool) (w : List Bool) : Armed trip ((rig trip).row (b::w)) := by
  rw [installed]
  exact arm _ _

theorem start (trip b : Bool) (w : List Bool) : seen ((rig trip).row (b::w)) 0=b := by
  rw [installed,Attach.encode]
  exact Attach.read (west trip) b w

theorem check_iff (trip b : Bool) (w : List Bool) (d n : Nat) :
    Check trip b w d n ↔ Attached trip ((rig trip).row (b::w)) d n := by
  rw [criterion (armed trip b w)]
  constructor <;> intro h k l <;> have g := h k l
  · rw [finite _ _ _ _ _ (by omega),finite _ _ _ _ _ (by have := Nat.div_le_self k (width trip);omega)] at g
    exact g
  rw [finite _ _ _ _ _ (by omega),finite _ _ _ _ _ (by have := Nat.div_le_self k (width trip);omega)]
  exact g

theorem bounded (trip b : Bool) (w : List Bool) (d n : Nat) (l : 0<d) (h : Check trip b w d n) :
    let x := (rig trip).row (b::w)
    (∀k,k<n → run x (417222*(d+k)) 220=pulse trip x k ∧
      run x (69889+417222*(d+k)) (-1)=pulse trip x k) ∧
    (∀j,width trip*j≤n → (queue trip x d j).head?=some (run x (417222*j) 220) ∧
      (queue trip x d j).length=d+(width trip-1)*j) := by
  have a := (check_iff _ _ _ _ _).mp h
  exact ⟨fun k u => ⟨a k u,(returned (armed _ _ _) a k u).2.2⟩,a.fifo l⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.FIFO
