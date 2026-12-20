import Rule30.GridRevisitThreshold

/-!
A stationary nonlinear register. Its former value is converted to a
delay and added to a literal population. The visible comparison cell
selects one of two Holly packets, which returns a new bit to site zero.
No pulse value enters the western installer.
-/
namespace Rule30.Grid.Revisit.Threshold
open HiddenTile Pace
open Buffer (idlePair)
open Restart (under realized)

structure Job where
  data : List Bool
  floor : Nat
  op : Turn.Command
  invert : Bool
  deriving DecidableEq

namespace Job

def valid (a : Job) := a.floor≤a.data.count true

def count (a : Job) (b : Bool) := a.data.count true+(a.op.action b).toNat

def result (a : Job) (b : Bool) := decide (a.floor<a.count b)

def out (a : Job) (v : Bool) := v ^^ a.invert

def step (a : Job) (b : Bool) := a.out (a.result b)

def cut (a : Job) := sample a.data.length a.floor

def port (a : Job) : Int := -68-↑(width (path a.data))+↑a.cut

def length (a : Job) := 5822+114*a.data.length-17*a.floor

def duration (a : Job) := 69+a.cut+(12022+10*a.length)

def pad (a : Job) (y : Row) := Adapter.east a.port a.length a.out y

def beam (a : Job) (y : Row) : Row := fun i =>
  if i< -68-↑(width (path a.data)) then under idlePair a.port a.cut (a.pad y) i
  else (Balance.image 0 (path a.data)).testBit (i-(-68-↑(width (path a.data)))).toNat

def load (a : Job) (y : Row) : Row := fun i =>
  if i< -137 then under Turn.tone (-68) 69 (a.beam y) i
  else (Turn.packet a.op).testBit (i+137).toNat

theorem limits {a : Job} (h : a.valid) :
    40≤a.length ∧ a.port+↑a.length-5763=0 ∧
    a.duration+153*a.floor=70320+1854*a.data.length := by
  have h' := List.count_le_length (a:=true) (l:=a.data)
  unfold valid at h
  unfold duration length port cut sample
  rw [Pace.length]
  omega

end Job

structure At (x : Row) (b : Bool) (y : Row) : Prop where
  bit : x 0=b
  west : ∀ i, i<0 → x i=y i

variable {a : Job} {x y : Row} {b : Bool}

theorem At.pulse (h : At x b (a.load y)) : Turn.Pulse x 0 b a.op := by
  refine ⟨?_,h.bit⟩
  intro i hi
  rw [h.west _ (by omega),Job.load,if_neg (by omega),show (0-137+↑i+137:Int).toNat=i by omega]

theorem At.first (h : At x b (a.load y)) : ∀i, i< -68 → run x 69 i=a.beam y i := by
  apply realized (d:=69) (t:=0) (c:=Turn.tone)
  · intro i hi
    rw [run,h.west _ (by omega),Job.load,if_pos (by omega)]
  intro r hr
  rw [Nat.zero_add,show (-68:Int)-↑(69:Nat)-↑(0:Nat)=0-137 by omega]
  exact h.pulse.path.1 r hr

theorem At.packets (h : At x b (a.load y)) :
    Cold (run x 69) (-68) 0 (path a.data) := by
  apply Balance.cold
  intro i hi
  rw [h.first _ (by omega),Job.beam,if_neg (by omega),
    show (-68-↑(width (path a.data))+↑i-(-68-↑(width (path a.data))):Int).toNat=i by omega]

theorem At.measured (h : At x b (a.load y)) (z : a.valid) :
    run x (69+a.cut) a.port=a.result b ∧
    ∀i, i<a.port → run x (69+a.cut) i=a.pad y i := by
  have v := (start h.pulse.signal).compare h.packets (k:=a.floor)
    (Nat.le_trans z (Nat.le_add_right _ _))
  rw [run_add]
  constructor
  · unfold Job.port Job.result Job.count Job.cut
    have e := v.2
    rw [Ruler.frame] at e
    exact e
  have g := realized (x:=run x 69) (d:=a.cut) (t:=0) (c:=idlePair) (j:=a.port) (y:=a.pad y) (by
    intro i hi
    unfold Job.port at hi
    rw [run,h.first _ (by omega),Job.beam,if_pos (by omega)]) (by
    intro r hr
    rw [Nat.zero_add,Job.port,show (-68:Int)-↑(width (path a.data))+↑a.cut-↑a.cut-↑(0:Nat)=
      -68-↑(width (path a.data)) by omega]
    exact v.1 _ hr)
  rw [Nat.zero_add] at g
  exact g

theorem returned (a : Job) (z : a.valid) (x : Row) (v : Bool) (y : Row)
    (p : x a.port=v) (q : ∀i, i<a.port → x i=a.pad y i) :
    At (run x (12022+10*a.length)) (a.out v) y := by
  have r := Adapter.flight (y:=y) a.out (Job.limits z).1 p q
  rw [(Job.limits z).2.1] at r
  simp only [Fir.view,Int.zero_add] at r
  exact ⟨r.1,r.2⟩

theorem At.advance (h : At x b (a.load y)) (z : a.valid) :
    At (run x a.duration) (a.step b) y := by
  rw [Job.duration,run_add]
  exact returned a z _ _ y (h.measured z).1 (h.measured z).2

theorem At.replace (h : At x b (a.load y)) (z : a.valid) (v : Bool) :
    At (run (Register.set (run x (69+a.cut)) a.port v) (12022+10*a.length))
      (a.out v) y := by
  apply returned a z
  · simp [Register.set]
  intro i hi
  rw [Register.set,if_neg (by omega),(h.measured z).2 _ hi]

end Rule30.Grid.Revisit.Threshold
