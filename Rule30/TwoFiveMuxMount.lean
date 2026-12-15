import Rule30.TwoFiveMuxAlarm

/-!
Attach the finite five-state consumer at any stationary mux.
All moving rays at or above its first operand are literally the
same, for all time. The one-write comparison also preserves them.
-/
namespace Rule30.Two.Feedback.Five.Mux
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm

def upper (x : Row) (a : Int) : Row := fun i => x (i+(a+9))
def distance (n : Nat) (d : Device) (a : Int) := port n d-(a+9)
def align (n : Nat) (d : Device) (a : Int) (z : Row) : Row :=
  fun i => z (i+distance n d a)
def joined (n : Nat) (d : Device) (x : Row) (a : Int) :=
  align n d a (board n d (upper x a))

theorem high (n : Nat) (d : Device) (x : Row) (a i : Int) (h : a+9≤i) :
    joined n d x a i=x i := by
  unfold joined align distance
  rw [show i+(port n d-(a+9))=port n d+(i-(a+9)) by omega,
    present _ _ _ _ (by omega),upper,Int.sub_add_cancel]

theorem rays (n : Nat) (d : Device) (x : Row) (a : Int) (t : Nat)
    (i : Int) (h : a+9≤i) :
    Ruler.frame (joined n d x a) t i=Ruler.frame x t i :=
  Ruler.same (high n d x a) t i h

theorem wires (n : Nat) (d : Device) (x : Row) (a : Int) (t : Nat)
    (i : Int) (h : a+9≤i) :
    run (board n d (upper x a)) t (i+distance n d a+t)=Ruler.frame x t i := by
  rw [←rays n d x a t i h,Ruler.frame]
  unfold joined align
  let f := board n d (upper x a)
  have g : (fun j => f (j+distance n d a))=fun j => f (j-(-distance n d a)) := by
    funext j
    congr
    omega
  rw [g,Recurrent.translate,show i+↑t-(-distance n d a)=i+distance n d a+t by omega]

theorem preserved (k : Nat) (d : Device) (x : Row) (a : Int) (t : Nat)
    (i : Int) (h : a+9≤i) :
    let r := upper x a
    let u := tick r k
    run (patch k d r) t (i+distance (k+1) d a+↑(u+t))=Ruler.frame x (u+t) i := by
  dsimp only
  let r := upper x a
  rw [←wires (k+1) d x a (tick r k+t) i h,run_add]
  apply light_cone
  intro j lo _
  have b : 4≤phase r k ∧ phase r k≤5 := timing _
  have p : 4≤tick r k := by unfold tick;omega
  unfold distance at lo
  unfold r at b p
  exact if_neg (by omega : j≠port (k+1) d+4-↑(phase (upper x a) k))

theorem reference {x : Row} {a : Int} (c : Core x a) :
    ref (upper x a)=fun i => x (i-(-(a+9))) := by
  funext i
  rw [ref,mount]
  split
  · rw [c.1 _ (by omega)]
    congr 1
    omega
  split
  · have e := c.2 (i+9).toNat (by omega)
    rw [show (i- -9).toNat=(i+9).toNat by omega,←e]
    congr 1
    omega
  rw [upper,show i+(a+9)=i-(-(a+9)) by omega]

theorem recorded {x : Row} {a : Int} (c : Core x a) (n : Nat) :
    output (upper x a) n=signal x a n := by
  rw [output,signal,reference c,Recurrent.translate,signal,
    show -9+8-(-(a+9))=a+8 by omega]

theorem respond {x : Row} {a : Int} (c : Core x a) (n : Nat) (d : Device) (t : Nat) :
    detector.fires (run (board n d (upper x a)) t) ↔
      t=Receiver.date (dateIn n) d ∧ d.action (Receiver.result (!signal x a n))=0 := by
  rw [pulse,recorded c]

theorem single {x y : Row} {a j : Int} (h : y j=(!x j))
    (e : ∀ i≠j, y i=x i) (hi : a+9≤j) (n : Nat) (d : Device) :
    board n d (upper y a)=Recurrent.toggle (board n d (upper x a)) (j+distance n d a) := by
  funext i
  rw [placement,Recurrent.toggle,placement,core,core,Meter.attach,Meter.attach]
  by_cases b : i<port n d
  · simp only [if_pos (by omega : i-port n d<0),if_neg (by unfold distance;omega : i≠j+distance n d a)]
  simp only [if_neg (by omega : ¬i-port n d<0),upper]
  split
  next t =>
    rw [show i-port n d+(a+9)=j by unfold distance at t;omega,h]
  next t => exact e _ (by unfold distance at t;omega)

end Rule30.Two.Feedback.Five.Mux
