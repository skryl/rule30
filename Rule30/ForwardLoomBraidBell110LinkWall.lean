import Rule30.ForwardLoomBraidBell110LinkResult

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

open Rotor.Front.Pair.Compass (bit DoubleTape.phase)

open Diagonal.Packets.Spatial (determines)
open Diagonal.Packets.Ground (right)

theorem held (a : Bool) : LeftEq (active (run (seed a) 20158)) low :=
  (coupled a).output.full.1

theorem wall (a : Bool) (t : Nat) (i : Int) (l : i+2*↑t< -22010) :
    Ruler.frame (seed a) (21163+t) i=stock (99+t) (i+21981) := by
  have z : Ruler.frame (active (run (seed a) 20158)) t (i+21981)=Ruler.frame (stock 99) t (i+21981) := by
    apply light_cone
    intro j _ u
    rw [held a _ (by omega),low,if_pos (by omega)]
  rw [Rotor.Front.Pair.Compass.DoubleTape.phase,Ruler.frame,active,view_run,
    ←run_add,←run_add,view] at z
  rw [Ruler.frame,show i+↑(21163+t:Nat)= -818+(i+21981+↑t) by omega,
    show 21163+t=20158+(1005+t) by omega]
  exact z

theorem west :
    ∃b d : Nat,0<d ∧ ∀a : Bool,∀i : Int,i≤ -23000-↑b → seed a (i-d)=seed a i := by
  have p (i : Int) (l : i≤ -23000) : right (seed false) (21163+101) i=
      right (seed false) 21163 (i+↑(101:Nat)) := by
    change Ruler.frame _ (21163+101) i=Ruler.frame _ (21163+0) _
    rw [wall _ _ _ (by omega),wall _ _ _ (by omega),stock,stock]
    exact bit.same (by omega)
  obtain ⟨b,d,l,_,w⟩ := (determines (d:=101) (by decide) (by decide) p).repeats
  refine ⟨b,d,l,?_⟩
  intro a i u
  cases a
  · exact w i u
  have m := w i u
  have z (j : Int) (h : j≠45) : seed true j=seed false j :=
    Classical.byContradiction (fun v => h ((oneCell j).mp v))
  rw [z _ (by omega),z _ (by omega),m]

def witness (u : Nat) : Nat := (0x100020000030001010002000200020002000200020001000100010001000004010100010001010001000004010002000501010001000200050100000401000004010001000100010001000101000200010001000200020000030001000003000200020000 >>> (8*u)) &&& 255

set_option maxHeartbeats 3000000 in
theorem aperiodic : ∀u : Fin 101,u.val≠0 →
    bit (witness u.val) ≠ bit (↑(witness u.val)+11*↑u.val) := by decide +kernel

theorem odd (j : Nat) : (2*2^j)%101≠0 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ,←Nat.mul_assoc];omega

theorem discrepancy (a : Bool) (j : Nat) :
    let t : Nat := 2*2^j
    ∃i : Int,-22300-2*↑t≤i ∧ i+2*↑t< -22010 ∧
      Ruler.frame (seed a) 21163 i ≠ Ruler.frame (seed a) (21163+t) i := by
  let t : Nat := 2*2^j
  let v := witness (t%101)
  have l := aperiodic ⟨t%101,by omega⟩ (odd j)
  let b : Int := -22300-2*↑t
  let i : Int := b+((↑v-(95+(b+21981)+11*99))%101)
  have u : -22300-2*↑t≤i ∧ i+2*↑t< -22010 := by unfold i b;omega
  refine ⟨i,u.1,u.2,?_⟩
  change Ruler.frame _ (21163+0) i≠Ruler.frame _ (21163+t) i
  rw [wall _ _ _ (by omega),wall _ _ _ u.2,stock,stock,
    bit.same (j:=v) (by unfold i;omega),
    bit.same (i:=95+(i+21981)+11*↑(99+t:Nat)) (j:=v+11*↑(t%101:Nat)) (by unfold i;omega)]
  exact l

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
