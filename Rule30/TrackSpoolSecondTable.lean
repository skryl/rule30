import Rule30.TrackSpoolSecond

/-! A three-state transfer through ordinary period-five stock.
Each lane has one 11b00 group and all other groups are 11100.
The inverse depth is 24. The first hundred cells contain nine
transient marks. After that every twenty cells give the same panel
including both carry bits and a common zero. -/
namespace Rule30.TrackSpool.Second
open HiddenTile.Ivy.Fifo (Word)
open RingScan.Carry
open Cross (Column cross)
set_option Elab.async false
set_option maxHeartbeats 9500000
set_option maxRecDepth 5000

def triple (v : List Nat) : Column := v.map (fun n => if n=0 then cold else if n=1 then warm else hot)
def entry : Count → Column
  | .none => triple [2,2,1,2,0,2,2,1,2,0,2,2,1,2,0,2,2,1,2,0,2,2,1,2]
  | .one => triple [0,2,1,2,2,2,1,2,0,2,0,2,2,1,2,1,2,0,2,2,1,0,2,0]
  | .two => triple [2,2,1,0,2,2,1,0,0,2,2,1,2,1,2,0,2,2,2,2,1,2,0,2]

def stock := Cross.stock ++ Cross.stock
def core (b : Bool) := Cross.input b ++ Cross.fill Cross.stock 9 ++ Cross.input true
def panel (u : Count) := (cross (entry u) stock).2
def burst (u : Count) (b : Bool) := (cross (entry u) (core b)).2
def stopOne (u : Count) (b : Bool) := decide (u=.one) && !b
def mid (u : Count) (b : Bool) := decide (u=.one) && b
def late (u : Count) := decide (u=.two)
def switch := [22,26,31,37,46,47,66,67]
def peek (v : Word) := (v[21]?,switch.map fun j => v[j]?)

theorem persistent (u : Count) : cross (entry u) stock=(entry u,panel u) ∧
    (panel u)[1]?=some false ∧ (panel u)[5]?=some u.p ∧
    (panel u)[8]?=some u.clear ∧ (panel u)[16]?=some (late u) := by
  cases u <;> decide +kernel

theorem observe {u : Count} {b : Bool} (a : u.valid b) :
    (cross (entry u) (core b)).1=entry (u.step b) ∧
    peek (burst u b)=(some (stopOne u b),List.replicate 8 (some (mid u b))) := by
  cases u <;> cases b <;> first | simp [Count.valid] at a;done | decide +kernel

theorem small (u : Count) : (panel u).length=20 := Cross.width _ _
theorem bound (u : Count) (b : Bool) : (burst u b).length=100 := Cross.width _ _

theorem indices {u : Count} {b : Bool} (a : u.valid b) {j : Nat} (l : j<8) :
    switch[j]'l<100 ∧ (burst u b)[switch[j]'l]?=some (mid u b) := by
  have h : ∀ k : Fin 8,switch[k.val]'k.isLt<100 := by decide
  refine ⟨h ⟨j,l⟩,?_⟩
  have e := congrArg Prod.snd (observe a).2
  change (switch.map fun i => (burst u b)[i]?)=List.replicate 8 (some (mid u b)) at e
  have f := congrArg (fun xs => xs[j]?) e
  simp only [List.getElem?_map,List.getElem?_eq_getElem (show j<switch.length from l),
    Option.map_some,List.getElem?_replicate,l,↓reduceIte] at f
  exact Option.some.inj f

end Rule30.TrackSpool.Second
