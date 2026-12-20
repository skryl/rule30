import Rule30.TrackSpoolQuotientField
import Rule30.Pulse
import Rule30.TransitFrontRays

/-!
Effective fresh addresses. At a delay equal to a large power of two
times 1776, the whole computational region is restored. The front has
moved a nonzero number of phases modulo 34 at its new leading edge.
Consequently a changed ray exists strictly inside the western stock.
-/
namespace Rule30.TrackSpool.Quotient.Field
open LampStop.Octave (Op)
open HiddenFollow.Phase (body)
open HiddenFollow.Phase.Tap (background)
open Grid.Revisit.PhaseCounter.Wheel.Hold (idle)
open Ruler (frame)
open Transit.Front (Rays)

def stage (x : Row) (n : Nat) := frame x (age n)
def site (n d : Nat) : Int := -(span n:Int)-1-↑d
def period (n : Nat) := 1776*Pulse.delay 305 (span n)
def rounds (n i : Nat) := Pulse.delay 305 (span n)*2^i
def spacing (n i : Nat) := period n*2^i

theorem budget (n i : Nat) : spacing n i=1776*rounds n i := by
  rw [spacing,period,rounds,Nat.mul_assoc]

theorem long (n i : Nat) : 1788<spacing n i := by
  have a : 2≤2^(305+span n) := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤305+span n by omega)
  have b := Nat.le_mul_of_pos_right (2^(305+span n)) (Nat.two_pow_pos i)
  rw [budget,rounds,Pulse.delay]
  omega

theorem east (q : Fin 8) (v : List Op) (m t : Nat) (r : Int)
    (l : -(span v.length:Int)≤r) :
    frame (board q v) (t+Pulse.delay 305 (span v.length)*m) r=frame (board q v) t r := by
  have h : Pulse.Blank (board q v) 305 :=
    fun j e => (outside q v).2 j (by omega)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (Pulse.periodic h _ _ r l).trans ih

theorem reset (q : Fin 8) (v : List Op) (i t : Nat) (r : Int)
    (l : -(span v.length:Int)≤r) :
    frame (board q v) (t+spacing v.length i) r=frame (board q v) t r := by
  rw [spacing,period,Nat.mul_comm 1776,Nat.mul_assoc]
  exact east q v _ _ _ l

theorem power (e : Nat) : 2^e%17≠0 := by
  induction e with
  | zero => decide
  | succ e ih => rw [Nat.pow_succ];omega

def spot (r : Nat) := [0,0,0,1,0,2,2,0,1,1,7,0,2,0,1,0,0][r]!

set_option exponentiation.threshold 1400 in
private theorem distinct : ∀r : Fin 17,r.val≠0 →
    spot r.val<8 ∧ background 30 (spot r.val)≠background (30+26*r.val) (spot r.val) :=
  by decide +kernel

def edge (n i : Nat) := 2388*rounds n i+spot (rounds n i%17)

theorem phase (n i : Nat) :
    let k := rounds n i
    let d := spot (k%17)
    background 30 d≠background 30 (2388*k+d) := by
  let k := rounds n i
  let d := spot (k%17)
  have l : k%17≠0 := by unfold k rounds Pulse.delay;rw [←Nat.pow_add];apply power
  obtain ⟨a,b⟩ := distinct ⟨k%17,by omega⟩ l
  change d<8 at a
  change background 30 d≠background (30+26*(k%17)) d at b
  change background 30 d≠background 30 (2388*k+d)
  apply mt _ b
  intro eq
  rw [eq,background,background,body,body,
    show (30+13*((2388*k+d)/1194))%34=(30+26*(k%17)+13*(d/1194))%34 by omega,
    show (2388*k+d)%1194=d%1194 by omega]

theorem wave (q : Fin 8) (v : List Op) (k d : Nat) :
    frame (stage (board q v) v.length) (1776*k) (site v.length (2388*k+d)) =
      background 30 d := by
  rw [stage,←Ruler.add,frame,site,(train q v k).2 _ (by unfold span exit age;omega),
    idle,if_pos (by unfold span exit age;omega)]
  congr 1
  unfold span exit age
  omega

theorem blank (q : Fin 8) (v : List Op) (d : Nat) :
    stage (board q v) v.length (site v.length d)=background 30 d := by
  simpa only [Nat.mul_zero,Nat.zero_add,Ruler.origin] using wave q v 0 d

def changed (z : Row) (n i d : Nat) :=
  frame z (spacing n i) (site n d) ^^ z (site n d)

def tap (z : Row) (n i : Nat) := Odometer.first (changed z n i) (edge n i)
def position (z : Row) (n i : Nat) := site n (tap z n i)

theorem differs (q : Fin 8) (v : List Op) (i : Nat) :
    changed (stage (board q v) v.length) v.length i (edge v.length i)=true := by
  rw [changed,blank,budget,edge,wave]
  exact (show ∀a b : Bool,a≠b → (a ^^ b)=true by decide) _ _ (phase v.length i)

theorem rays (q : Fin 8) (v : List Op) :
    let z := stage (board q v) v.length
    Rays z (period v.length) (position z v.length) := by
  let n := v.length
  let z := stage (board q v) n
  intro z' i
  obtain ⟨_,prior,last⟩ := Odometer.first_spec (changed z n i) (edge n i)
  change Rightmost (frame z (spacing n i)) z (site n (tap z n i))
  constructor
  · intro eq
    have w : changed z n i (tap z n i)=false := by simp [changed,eq]
    rw [show tap z n i=edge n i from last w] at w
    exact Bool.noConfusion (w.symm.trans (differs q v i))
  intro r h
  by_cases l : -(span n:Int)≤r
  · rw [show z=frame (board q v) (age n) by rfl,←Ruler.add]
    exact reset q v _ _ _ l
  have w := prior (-(span n:Int)-1-r).toNat (by unfold site tap at *;omega)
  simpa [changed,Odometer.blank,show site n (-(span n:Int)-1-r).toNat=r by
    unfold site;omega] using w

theorem fresh (q : Fin 8) (v : List Op) (i : Nat) :
    i≤tap (stage (board q v) v.length) v.length i := by
  have h := (rays q v).upper i
  unfold position site at h
  omega

end Rule30.TrackSpool.Quotient.Field
