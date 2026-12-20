import Rule30.TrackSpoolSpindleAxleDialMeterCycleGate

/-!
One physical bit controls the repeating transition, not just the
immediate two-ray update. Changing it at age 29 is equivalent, for
the entire future on this register and to the east, to having started
the other mode with the same data and the same incoming pulse.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle
open Ruler (frame)
open Zero (Pending bit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6100

def set (x : Row) (j : Int) (e : Bool) (p : Pair) : Row := fun i=>
  if i<j-36 then (seed e p).testBit (i-(j-54)).toNat else x i

def trial (x : Row) (j : Int) (r : Nat) := frame (toggle (frame x 29) j) r

variable {j : Int} {x : Row} {b e : Bool} {p : Pair} {n k : Nat}

theorem Visit.other (h : Visit x j b e p n) :
    Visit (set x j (!e) p) j b (!e) p n := by
  refine ⟨?_,h.2.east (fun _ _=>if_neg (by omega))⟩
  intro i l
  rw [set,show (j-54+↑i-(j-54)).toNat=i by omega]
  split
  · rfl
  have a : ∀q : Bool,∀y : Pair,∀r : Fin 30,
      18≤r.val → (seed (!q) y).testBit r.val=(seed q y).testBit r.val :=
    by decide +kernel
  exact (a e p ⟨i,l⟩ (by dsimp;omega)).trans (h.1 _ l)

theorem Visit.switch (h : Visit x j b e p n) (r : Nat) :
    ∀i,j-54≤i → trial x j r i=frame (set x j (!e) p) (29+r) i := by
  rw [Ruler.add]
  apply Ruler.same
  intro i l
  by_cases a : i<j-36
  · have g := (h.expose.flip (i-(j-54)).toNat (by omega)).symm.trans
      (h.other.expose _ (by omega))
    rwa [show j-54+↑(i-(j-54)).toNat=i by omega] at g
  rw [toggle,if_neg (by omega)]
  exact Ruler.same (a:=j-36) (x:=x) (y:=set x j (!e) p)
    (fun _ _=>(if_neg (by omega)).symm) _ _ (by omega)

theorem Visit.future (h : Visit x j b e p n) (l : k≤n) :
    Show (trial x j (192*k)) j (!e) (state (!e) p k) (bit (n-k) b) := by
  intro i a
  rw [h.switch _ _ (by omega),Nat.add_comm]
  exact h.other.result l _ a

theorem Visit.resume (h : Visit x j b e p n) (z : 0<k) (l : k≤n) :
    Visit (trial x j (192*k-29)) j b (!e) (state (!e) p k) (n-k) := by
  have a := h.other.epochs l
  have u := h.switch (192*k-29)
  rw [show 29+(192*k-29)=192*k by omega] at u
  refine ⟨?_,a.2.east (fun _ _=>u _ (by omega))⟩
  intro i r
  rw [u _ (by omega)]
  exact a.1 _ r

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle
