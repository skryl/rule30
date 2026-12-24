import Rule30.CouplerStripeValveResult
import Rule30.BobbinLogicTailPrimeEpochSwitchStripLive

/-! Continue the six-periodic carrier indefinitely. The two
literal input cells remain the only program changes. After four
ticks the right half is blank outside a short computed word. -/
namespace Rule30.WriteChain.Ignition
open Strip
open Halo (Near Mark)
open Valve (Mode target guard device)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def field (v : Mode) (d q : Bool) : Row := fun j =>
  if j=target v then d else if j=guard v then q else Forge.west (Forge.slot 1) j

theorem exterior (v : Mode) (d q : Bool) :
    (∀j≤0,field v d q j=stripe j) ∧
    (∀j≥18,field v d q j=Duplex.carrier (j+2)) := by
  constructor
  · intro j l
    rw [field,if_neg (by unfold target;omega),if_neg (by unfold Valve.guard target;omega),
      Forge.west,if_pos l]
  intro j l
  rw [field,if_neg (by unfold target;omega),if_neg (by unfold Valve.guard target;omega),
    Forge.west,if_neg (by omega),if_neg (by omega)]
  rfl

theorem near (n a : Nat) (v : Mode) (d q : Bool) :
    Near (device n a v d q) (field v d q) (↑(Forge.center n a 1)-13) := by
  intro j l
  rw [device,field,Forge.left n a 1 _ l]

theorem signal (v : Mode) (d q : Bool) : run (field v d q) 10 17=(d || q) := by
  have z := Forge.size 0 0 1
  rw [←(near 0 0 v d q).after 10 _ (by omega)]
  exact (Valve.prelude 0 0 v d q).2.2.2.2.2.1

def pairs (v : Mode) (d q : Bool) :=
  if d then 6 else if q then 6+v.val else 8

def word (v : Mode) (d q : Bool) : Word :=
  if d then
    if q then
      if v.val=0 then [false,false,false,true,false,true,true,true]
      else [false,false,true,true,false,true,true,false,true]
    else if v.val=0 then [false,false,true,false,true,false,true]
      else [false,false,true,true,true,true,false,true]
  else if q then
    if v.val=0 then [false,false,true,true,true,true,false,true]
    else [true,true,false,false,true,true,true]
  else [true]

def loaded (v : Mode) (d q : Bool) := seed (pad (pairs v d q) (word v d q))

theorem size (v : Mode) (d q : Bool) :
    17≤2*pairs v d q+(word v d q).length ∧
    2*pairs v d q+(word v d q).length≤21 := by
  revert v d q
  decide +kernel

theorem valid (v : Mode) (d q : Bool) :
    normal (word v d q) ∧ Final true (word v d q) := by
  obtain ⟨k,h⟩ := v
  have : k=0 ∨ k=1 := by omega
  rcases this with e|e <;> subst k <;> cases d <;> cases q <;> exact ⟨rfl,rfl⟩

theorem prepare (v : Mode) (d q : Bool) : run (field v d q) 4=loaded v d q := by
  have f : ∀s : Mode,∀a b : Bool,∀i : Fin 21,
      run (field s a b) 4 (↑i.val+1)=loaded s a b (↑i.val+1) := by decide +kernel
  funext j
  by_cases h : j≤0
  · have p (t : Nat) : ∀k≤(2:Int)*↑(0:Nat),run (field v d q) t k=stripe k := by
      induction t with
      | zero => exact fun _ l => (exterior v d q).1 _ (by omega)
      | succ t ih => exact Duplex.advance ih
    rw [p 4 _ (by omega),loaded,seed,if_pos h]
  by_cases g : j≤21
  · let i : Fin 21 := ⟨(j-1).toNat,by omega⟩
    have z := f v d q i
    rwa [show (↑i.val:Int)+1=j by dsimp [i];omega] at z
  have c := (exterior v d q).2
  have b := Duplex.shifted (x:=field v d q) (y:=Duplex.carrier) (d:= -2)
    (a:=j-2) (b:=j+6) (fun i l _ => by
      rw [c _ (by omega),show -2+i+2=i by omega]) 4 (j+2) (by omega) (by omega)
  rw [show -2+(j+2)=j by omega,Forge.carrier] at b
  rw [b,loaded,seed,if_neg h,empty_above _ (by rw [padSize];have := size v d q;omega)]

end Rule30.WriteChain.Ignition
