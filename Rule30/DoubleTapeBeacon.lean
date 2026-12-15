import Rule30.DoubleTapeDispatchRing
import Rule30.TwoFiveGuardedReturn

/-! A prime-duration return. A command guarded by a one first
enters an actual A register, then 6703 west copies and fourteen
geometric returns bring its carry back to the starting site. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Beacon
open Ruler
open Routing.Op (LeftEq Pins)
open Two.Feedback.Five
open Loop (Reached)
set_option Elab.async false

def route : Nat → Row → Row
  | 0,y => y
  | n+1,y => Ring.east.make (route n y)

def invert : Nat → Bool → Bool
  | 0,q => q
  | n+1,q => invert n (!q)

def rest (y : Row) := Guarded.compile (Guarded.delay 6703) (route 14 y)
def plan (y : Row) := Ring.body false (rest y)
def period : Nat := 91639
def cut (x : Row) := flip (run x 1211) (-936)

variable {x y : Row} {n k : Nat}

theorem route.pins (n : Nat) (p : Pins x k y) :
    Pins (route n x) (5420*n+k) (route n y) := by
  induction n with
  | zero => simpa [route] using p
  | succ n ih =>
    rw [route,route,show 5420*(n+1)+k=Ring.east.cells+(5420*n+k) by
      rw [show Ring.east.cells=5420 by rfl];omega]
    exact Ring.east.preserve ih

theorem route.go (a : LeftEq x (route n y)) (g : x 1=true) :
    Reached (Guarded.after x (5973*n) (5420*n)) y (invert n (x 0)) := by
  induction n generalizing x with
  | zero =>
    have e : Guarded.after x (5973*0) (5420*0)=x := by
      funext i;simp [Guarded.after,shift,Ruler.origin]
    rw [e,invert]
    exact ⟨a,rfl,g⟩
  | succ n ih =>
    rw [route] at a
    obtain ⟨_,l,b,u⟩ := Ring.east.send a g
    change Guarded.after x 5973 5420 0=_ at b
    rw [Ring.east.act] at b
    have r := ih (x:=Guarded.after x 5973 5420) l u
    rw [Guarded.after_after,b,show 5973+5973*n=5973*(n+1) by omega,
      show 5420+5420*n=5420*(n+1) by omega] at r
    exact r

theorem rest.go (a : LeftEq x (rest y)) (g : x 1=true) :
    Reached (Guarded.after x 90325 89286) y (x 0) := by
  obtain ⟨_,l,b,u⟩ := Guarded.go (Guarded.delay 6703) a g
  rw [Guarded.delay.ticks,Guarded.delay.cells] at l b u
  rw [Guarded.delay.compute] at b
  have r := route.go l u
  rw [Guarded.after_after,b,show invert 14 (x 0)=x 0 by cases x 0 <;> decide] at r
  exact r

theorem plan.pins (p : Pins x k y) : Pins (plan x) (period+k) (plan y) := by
  have a := Guarded.compile.preserve (Guarded.delay 6703) (route.pins 14 p)
  rw [Guarded.delay.cells] at a
  have b := Ring.body.pins false a
  rw [show Loop.width false=1 by rfl,
    show 2352+1+(2*6703+(5420*14+k))=period+k by unfold period;omega] at b
  exact b

theorem time (x : Row) : Ring.before x false=Guarded.after x 1314 2353 := by
  rw [Ring.before,Ring.formed.time,Guarded.after_after]
  rfl

private theorem aligned (x : Row) (t w : Nat) (h : (-1141:Int)+t-w=0) :
    Guarded.after (shift x (-1141)) t w=run x t := by
  rw [Loop.moved,h]
  funext i
  rw [shift,Int.add_zero]

theorem altered (x : Row) :
    Guarded.after (Ring.modified x false) 90325 89286=run (cut x) (period-1211) := by
  rw [Ring.modified,Ring.contact.edit,Guarded.after_after,
    show Loop.ticks false-35+90325=period-1211 by decide]
  exact aligned (cut x) _ _ (by decide)

theorem plan.go (a : LeftEq x (plan y)) (g : x 1=true) :
    Ring.Gate x false ∧ Reached (Guarded.after x period period) y (x 0) ∧
    Reached (run (cut x) (period-1211)) y (!(x 0)) := by
  obtain ⟨h,b,c⟩ := Ring.body.send a g
  have z := rest.go b.1 b.2.2
  have r := rest.go c.1 c.2.2
  rw [b.2.1,Bool.xor_false,time,Guarded.after_after] at z
  rw [c.2.1,Bool.xor_false,altered] at r
  exact ⟨h,z,r⟩

def tile : Guarded.Tile where
  ticks := period
  cells := period
  pos := by decide
  act := id
  make := plan
  Observed x := Ring.Gate x false
  preserve := plan.pins
  send := by
    intro x y a g
    have e := plan.go a g
    exact ⟨e.1,e.2.1⟩

def material := Guarded.tape (fun _ => tile) 0
def Ready (x : Row) := Guarded.Ready tile x

theorem Ready.input (h : Ready x) : LeftEq x (plan material) := by
  have b := Guarded.supply (fun _ => tile) 0
  rw [Guarded.repeated (i:=0) (k:=1) (fun _ _ => rfl)] at b
  exact h.1.trans b

theorem Ready.next (h : Ready x) :
    Ring.Gate x false ∧ Ready (run x period) ∧ run x period 0=x 0 :=
  Guarded.Ready.advance (d:=tile) h rfl rfl

theorem Ready.switched (h : Ready x) :
    Ready (run (cut x) (period-1211)) ∧ run (cut x) (period-1211) 0=(!x 0) := by
  have a := (plan.go h.input h.2).2.2
  exact ⟨⟨a.1,a.2.2⟩,a.2.1⟩

theorem Ready.cycle (h : Ready x) (n : Nat) :
    Ready (run x (period*n)) ∧ run x (period*n) 0=x 0 := by
  induction n with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ,run_add]
    exact ⟨ih.1.next.2.1,ih.1.next.2.2.trans ih.2⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Beacon
