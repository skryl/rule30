import Rule30.CompassPulseSocket

/-!
A tap far enough from the origin leaves room for the test word.
There is no upper bound on the tap index, the word length or the
number of additional digits to be preserved in the idle branch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pulse
open Ruler (frame add)
open HeadContact (single Train)

def window (i : Nat) := (single.distance i-2)/2

structure Job where
  a : Word
  i : Nat
  extra : Nat
  fits : latency a≤window i

namespace Job
variable (q : Job)

def make (a : Word) (extra : Nat) : Job where
  a := a
  i := 2*latency a+1
  extra := extra
  fits := by
    have lo := (single.bounds (2*latency a+1)).1
    unfold window
    omega

def width := q.extra+1
def P := 2^q.i
def L := window q.i
def K := latency q.a
def offset := q.L-q.K
def r := single.ray q.i
def w : Int := -2*↑q.L
def d : Int := -2*↑q.offset
def low := single.ray (q.i+q.width)
def Q := HeadBoundary.power (single.distance (q.i+q.width)+1)
def delay := flight q.r q.w

theorem ordering : q.low<q.r ∧ q.r<q.w ∧ q.w+1<q.d ∧ q.d≤0 := by
  have lo := single.increasing (show q.i<q.i+q.width by unfold width;omega)
  have pos : 2≤q.K := by unfold K latency;omega
  have fit : q.K≤q.L := q.fits
  unfold low r Train.ray w d offset L window at *
  rw [show single.site=0 from rfl]
  omega

theorem span : q.w=q.r+2 ∨ q.w=q.r+3 := by
  have fit : q.K≤q.L := q.fits
  have pos : 2≤q.K := by unfold K latency;omega
  unfold r Train.ray w L window at *
  rw [show single.site=0 from rfl]
  omega

theorem lead : q.offset+q.K=q.L := Nat.sub_add_cancel q.fits

theorem reaches : q.w+2*↑q.K=q.d := by
  have := q.lead
  unfold d w
  omega

theorem speed : 0<q.delay ∧ q.delay≤2 ∧ q.L+q.delay≤q.P ∧ q.K+2≤q.Q := by
  have a := q.span
  have fit : q.K≤q.L := q.fits
  have big := HeadBoundary.capacity (single.distance (q.i+q.width)+1)
  have next := single.increasing (show q.i<q.i+q.width by unfold width;omega)
  have limit : single.distance q.i<2*q.P := by
    have h := (single.bounds q.i).2
    rwa [Train.spacing,show single.period=1 from rfl,Nat.one_mul] at h
  unfold delay flight r Train.ray w L window Q at *
  rw [show single.site=0 from rfl] at *
  omega

def time (b : Nat) := q.P*(b+1)
def old (b : Nat) := single.phase (q.time b)
def launch (b : Nat) := frame (q.old b) q.offset
def read (b : Nat) := frame (q.old b) q.L
def parity (b : Nat) := decide (b%2=0)

theorem advance (b : Nat) : frame (q.launch b) q.P=q.launch (b+1) := by
  rw [launch,launch,←add,Nat.add_comm,add,old,old,time,time,Nat.mul_succ _ (b+1),
    single.phase_add,show single.period=1 from rfl,Nat.one_mul]

theorem sample (b : Nat) : frame (q.launch b) q.K=q.read b := by
  rw [launch,←add,q.lead,read]

theorem upper (b : Nat) (j : Int) (h : q.r<j) :
    q.launch b j=frame single.seed q.offset j := by
  exact Ruler.same (a:=q.r+1)
    (fun k hk => single.armed q.i (b+1) k (show q.r<k by omega)) _ j (by omega)

theorem source (b : Nat) : q.launch b q.d=true := by
  have g := q.ordering
  rw [q.upper _ _ (by omega),frame,d,show -2*↑q.offset+↑q.offset=single.site-↑q.offset by
    rw [show single.site=0 from rfl];omega]
  exact (single.start.after _).1

theorem gap (b : Nat) (j : Int) (h : q.r<j) (u : j<q.d) : q.launch b j=false := by
  rw [q.upper _ _ h,frame]
  unfold d at u
  exact (single.start.after _).2 _ (by rw [show single.site=0 from rfl];omega)

theorem literal (b : Nat) : q.read b q.r=parity b := by
  have a := q.span
  have gap : ∀ j, q.r<j → j≤q.r+2*↑q.L → q.old b j=false := by
    intro j l u
    unfold w at a
    exact single.clear q.i (b+1) _ l (by rw [show single.site=0 from rfl];omega)
  rw [read,hold gap,old,time,P,r,single.value,parity]
  exact decide_eq_decide.mpr (by omega)

theorem finite (b : Nat) (j : Int) (h : j< -2*↑(q.time b+q.offset:Nat) ∨ 0<j) :
    q.launch b j=false := by
  rw [launch,old,Train.phase,show single.period=1 from rfl,Nat.one_mul,←add]
  have u : 0<q.time b+q.offset := Nat.add_pos_left
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)) _
  obtain ⟨n,eq⟩ : ∃ n, q.time b+q.offset=n+1 := ⟨_,(Nat.sub_add_cancel u).symm⟩
  rw [eq] at h ⊢
  have a := single.finite n j h
  rwa [Train.install,Train.phase,show single.period=1 from rfl,Nat.one_mul] at a

end Job
end Rule30.Rotor.Front.Pair.Compass.Pulse
