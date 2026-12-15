import Rule30.DoubleTapeProbeSweepLocal

/-! One external head suffices for every sample. During a sweep its
ray index changes by at most one per 256-tick visit. It returns
to −3 before the next sweep. This bound concerns the moving frame,
which itself travels east at one physical cell per tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
set_option Elab.async false

def far (w : Nat) := 256*radix w
def turn (w : Nat) := radix w*(far w+4)
def block (w : Nat) := radix w*(far w+262)

def head (w t : Nat) : Int :=
  -3 - ((min (t/radix w) (far w+3)-(t-turn w) : Nat) : Int)

def bit (z : Memory) (w t : Nat) := (advance z t).cells (head w t)

variable {z : Memory} {w t i : Nat}

theorem head.speed (w t : Nat) :
    head w t-1≤head w (t+1) ∧ head w (t+1)≤head w t+1 := by
  unfold head
  rw [Nat.succ_div]
  split <;> omega

theorem head.west (l : i≤far w+3) (m : t<radix w) :
    head w (radix w*i+t)= -3-(i:Int) := by
  have p : 0<radix w := by omega
  have u := Nat.mul_le_mul_left (radix w) l
  have v : turn w=radix w*(far w+3)+radix w := Nat.mul_succ ..
  rw [head,Nat.mul_add_div p,Nat.div_eq_of_lt m]
  omega

theorem head.home (w : Nat) : head w 0= -3 ∧ head w (block w)= -3 := by
  have := radix.min w
  have u : block w=turn w+radix w*258 := by
    rw [block,turn,show far w+262=far w+4+258 from rfl,Nat.mul_add]
  unfold head
  rw [Nat.zero_div]
  unfold far
  omega

theorem mouth.read (z : Memory) (w : Nat) :
    mouth z w=(bit z w 0 && bit z w (radix w) && bit z w (radix w*3)) := by
  have p : 0<radix w := by have := radix.min w;omega
  have a := head.west (i:=1) (by omega) p
  have b := head.west (i:=3) (by omega) p
  rw [Nat.mul_one,Nat.add_zero] at a
  rw [Nat.add_zero] at b
  rw [mouth,bit,bit,bit,advance.zero,(head.home w).1,a,b]
  rfl

def slotTime (w i : Nat) := radix w*3+radix w*(i+1)

theorem slot.inside (l : i<far w) (m : t<radix w) :
    slotTime w i+t<block w ∧ head w (slotTime w i+t)=ray i := by
  have v : slotTime w i=radix w*(i+4) := by
    rw [slotTime,←Nat.mul_add,show 3+(i+1)=i+4 by omega]
  have u := Nat.mul_le_mul_left (radix w) (show i+4+1≤far w+262 by omega)
  rw [Nat.mul_succ] at u
  rw [v,block,head.west (by omega) m]
  unfold ray
  omega

theorem slot.read (z : Memory) (l : i<far (w+1)) :
    let b := w+1
    slot (advance z (radix b*3)) b w i=
      code (bit z b (slotTime b i)) (bit z b (slotTime b i+radix w)) ∧
    slotTime b i+radix w<block b := by
  have p := radix.min w
  have m : radix w<radix (w+1) := by rw [radix.double];omega
  have f := slot.inside l (Nat.lt_trans (by omega : 0<radix w) m)
  rw [Nat.add_zero] at f
  have g := slot.inside l m
  refine ⟨?_,g.1⟩
  dsimp only [slot,bit]
  rw [f.2,g.2,slotTime,←advance.add,←advance.add,Nat.add_assoc]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
