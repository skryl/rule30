import Rule30.SuccinctBalanceOperand

/-! Widen the literal margin by whole periods if the carry is past
the ends of the tables. Its length can be chosen without reading the
address bits, the table entries or the new operand. -/
namespace Rule30.Succinct.Charge.Double.Carry
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge
open Rings.Pilot.Route.Runner.Product.Balance
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 3400

def edge (v u : Word) (a : List Bool) (j : Nat) :=
  let m := max (pad v (address a)).width (pad u (address a)).width
  850628*((max m (27*(2^a.length-1)+j+1)+28)/29)

def origin (v u : Word) (a : List Bool) (j : Nat) : Int := -1-↑(edge v u a j)
def length (v u : Word) (a : List Bool) (j : Nat) := edge v u a j+size (twice (address a))+20
def seed (v u : Word) (a : List Bool) (j d : Nat) : Seed :=
  ⟨origin v u a j,.lit (List.ofFn (fun i : Fin (length v u a j) =>
    extra v u a j d (origin v u a j+↑i.val)))⟩

theorem enough (v u : Word) (a : List Bool) (j : Nat) :
    place a j+7≤edge v u a j ∧
    29332*max (pad v (address a)).width (pad u (address a)).width≤edge v u a j := by
  have h := valid a
  unfold edge place rank
  dsimp only
  omega

theorem install (v u : Word) (a : List Bool) (j d : Nat) :
    (seed v u a j d).row westSide eastSide=extra v u a j d := by
  funext p
  obtain ⟨e,g⟩ := enough v u a j
  have s : (seed v u a j d).start=origin v u a j := rfl
  have w : (seed v u a j d).body.width=length v u a j := List.length_ofFn
  have f := fixed (pad v (address a)) (pad u (address a)) (address a) true
  rw [Seed.row,s]
  split
  · rw [westSide,atRing,extra,Quad.Pins.apart _ _ _ _ _ (by unfold origin at *;omega)
      (by unfold origin at *;omega),board,f.1 p (by unfold origin at *;omega)]
    congr 1
    unfold origin edge at *
    dsimp only at *
    omega
  simp only [w]
  split
  next l =>
    have h : origin v u a j+↑(p-origin v u a j).toNat=p := by omega
    simp only [seed,Word.bit,Word.lookup,List.getElem?_ofFn,dif_pos l,Option.getD_some,h]
  have b : 19+↑(size (twice (address a)))≤p := by unfold length origin at *;omega
  rw [rightBit,extra,Quad.Pins.apart _ _ _ _ _ (by omega) (by omega),board,f.2 p b,
    Wall.eastern,LampStop.Carrier29.east,LampStop.Carrier29.east]
  congr 1
  unfold length size origin at *
  omega

end Rule30.Succinct.Charge.Double.Carry
