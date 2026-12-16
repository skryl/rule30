import Rule30.TrackChimeSprintContact
import Rule30.CenterMasks

/-! An earlier aperture in a live Octet request. Ten ticks before
delivery, the running rail fixes the eleven western cells used here.
A seven-cell guard immediately to the east transfers the eighth bit
to a literal Courier word. -/
namespace Rule30.QueueVeto.Aperture
open TagRelay TagRelay.Apex
open TrackChime
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open HiddenTile.Fir (view)
open Packet (Has agree evolve)
open Plan.Packed (join)
open Ruler (frame)
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
set_option Elab.async false

def guard (b : Bool) := if b then (190:Nat) else 62
def prefixBits (b : Bool) := join 1 11 1130 (guard b)
def Face (x : Row) := Has x 266 11 1130
def Input (x : Row) (b : Bool) := Has x 277 8 (guard b)
def Arrives (x : Row) (b : Bool) := Has x 276 5 (Courier.word b)

variable {x y : Row} {b : Bool}

theorem lane (h : Ready x (Octet.issue y) 5) : Face (run x 13722) := by
  have a := (routed (r:=Octet.plate) (n:=1157) (y:=y) h (by decide)).sent
  obtain ⟨_,z,g,e⟩ := a
  have p := plan.travel 1156 5
  have l : plan.offset 5=0 := rfl
  rw [l] at p
  have raw : ∀ k : Fin 11,(1130:Nat).testBit k.val=
      if -12149+(k.val:Int)= -12140 then false
      else Rotor.Front.Pair.Compass.stock (90+13060) (-12149+↑k.val) := by decide +kernel
  intro i u
  let j : Int := -12149+↑i
  have v := Ivy.reached (g.2.right (1156+plan.extra 5)).1 j (by
    have k := p.2
    change _= -12140+2*(↑(0:Nat):Int)-3 at k
    unfold j;omega)
  have t : plan.start 5+10*(1156+plan.extra 5)=13060 := p.1.symm
  have s : plan.place 5-3-9*↑(1156+plan.extra 5:Nat)= -12143 := p.2
  rw [←Ruler.add,t,Nat.add_assoc,t,s] at v
  have z0 := Ruler.same e 13060 j (by
    change (-12149:Int)-2≤j
    unfold j;omega)
  rw [frame,start,Fir.view_run,view,←run_add,
    show 662+13060=13722 from rfl,show -645+(j+↑(13060:Nat))=266+(i:Int) by unfold j;omega] at z0
  rw [z0,v]
  exact raw ⟨i,u⟩

theorem land (s : Face x) (g : Input x b) : Arrives (run x 10) b := by
  have w : Has x 266 19 (prefixBits b) := Has.append s g
  let j : Fin 64 := ⟨Center.Reverse.word x 285 6,Center.Reverse.short ..⟩
  have u : Has x 285 6 j.val := fun _ l => Center.word_bit _ _ l
  have z := w.append u
  have v := z.after (m:=5) 10 (by decide)
  have table : ∀ a : Bool,∀ k : Fin 64,agree 5
      (evolve (join 1 19 (prefixBits a) k.val) 10) (Courier.word a)=true := by decide +kernel
  exact v.replace (Nat.le_refl _) (table b j)

theorem courier (h : Ready x (Octet.issue y) 5) (g : Input (run x 13722) b) :
    Arrives (run x 13732) b := by
  rw [show 13732=13722+10 from rfl,run_add]
  exact land (lane h) g

end Rule30.QueueVeto.Aperture
