import Rule30.Quad.GliderThresholdSeam

/-! The input has a common lower receiver for every word of a given
length. A moving Tally stream replaces the upper periodic clock. -/
namespace Rule30.Quad.Glider.Threshold
open Ruler Packet
open Tally (program Machine deck elapsed count)
open Branch (Block carrier)
open Table (Stable)

def time (n : Nat) := 3864*n
def edge (n : Nat) : Int := 14-↑(time n)
def source (n : Nat) : Int := 14+1184*↑n
def low (n : Nat) : Int := -296-144*↑(time n)

def top (w : Block) : Row := fun i => Tally.seed w (i-source w.length)
def bottom (n : Nat) :=
  Courier.rewind (carrier (edge n) 0) (fun i => Latched.seed false (i+↑(time n))) (edge n) (time n)
def seed (w : Block) := Courier.paste (top w) (bottom w.length) (edge w.length)

theorem endSlot (n : Nat) : source n-5048*↑n=edge n := by unfold source edge time;omega

theorem machine (w : Block) : Machine (top w) (source w.length) false (deck (program w)) := by
  constructor
  · intro i hi
    change i<38 at hi
    rw [top,Tally.seed,if_neg (by omega),if_pos (by omega),
      show (source w.length+↑i-source w.length).toNat=i by omega]
  apply Tally.Bank.of_road
  intro k hk
  rw [top,Tally.seed,if_pos (by omega)]
  rfl

theorem high (w : Block) (t : Nat) (k : Int) (g : edge w.length≤k) :
    frame (seed w) t k=frame (top w) t k :=
  same (a:=edge w.length) (fun i e => by rw [seed,Courier.paste,if_neg (by omega)]) t k g

theorem driver (n : Nat) : Stable (bottom n) (edge n) 44 (time n) := by
  intro i _ k hk
  rw [bottom,same (Courier.rewind_high _ _ _ _) i _ (by omega),Branch.carrierFrame,Nat.zero_add]
  exact Tally.seam (Branch.carrierCard _ i (edge n) (by omega)) k hk

theorem target (n : Nat) (k : Int) (g : k<14) :
    run (bottom n) (time n) k=Latched.seed false k := by
  have z := Courier.rewind_low (carrier (edge n) 0)
    (fun i => Latched.seed false (i+↑(time n))) (edge n) (time n)
    (k-↑(time n)) (by unfold edge;omega)
  rw [frame,Int.sub_add_cancel] at z
  simpa only [Int.sub_add_cancel] using z

theorem closure (w : Block) (g : 0≤count (program w) w.length) (k : Int) (e : k<14) :
    run (seed w) (time w.length) k=Latched.seed false k := by
  have u := ((machine w).run w.length).quiet
  rw [endSlot] at u
  have v : Stable (seed w) (edge w.length) 44 (time w.length) := by
    intro i hi p hp
    rw [high w i _ (by omega)]
    exact u i (by unfold time at hi;have := Tally.offset (program w) w.length;omega) p hp
  have a : Courier.Below (seed w) (bottom w.length) (edge w.length) := by
    intro i hi
    rw [seed,Courier.paste,if_pos hi]
  have z := v.equal (driver _) a (k-↑(time w.length)) (by unfold edge;omega)
  rwa [frame,frame,Int.sub_add_cancel,target _ _ e] at z

theorem background (n : Nat) (m : Nat) (e : n=17*m) (k : Int) (g : k≤low n) :
    bottom n k=Lamp.left k := by
  have u : Motion.Tailed (Lamp.outward (run (bottom n) (time n)) 0) 296 := by
    intro i
    rw [Lamp.outward,target _ _ (by omega),Latched.seed,if_pos (by omega),
      show (-(0-↑(296+i:Nat):Int)).toNat=296+i by omega]
  let i := (low n-k).toNat
  have z := Lamp.backwards (time n) u i
  rw [Lamp.outward,show (0:Int)-↑(296+144*time n+i:Nat)=k by unfold i low at *;omega] at z
  rw [z,Lamp.left,show (-k).toNat=296+i+816*(11592*m) by unfold i low time at *;omega,
    Lamp.repeat_col _ _ (by omega)]

theorem exteriors (w : Block) (m : Nat) (e : w.length=17*m) (k : Int) :
    (k≤low w.length → seed w k=Lamp.left k) ∧ (source w.length+38≤k → seed w k=false) := by
  constructor
  · intro u
    rw [seed,Courier.paste,if_pos (by unfold low edge at *;omega),background _ _ e _ u]
  intro u
  rw [seed,Courier.paste,if_neg (by have := endSlot w.length;omega),top,Tally.seed,
    if_neg (by omega),if_neg (by omega)]

end Rule30.Quad.Glider.Threshold
