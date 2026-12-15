import Rule30.CompassGrowthCounterScaleGate

/-!
The observer keeps the current launch index m. Direction and
completion come from one ordinary update. Only on a finished
outgoing leg does it sample the later auxiliary write.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
open Ruler (frame)
open Stop (odd)
open Stop.Wave (tip)
open Two (Config)

def read (z : Row) (m : Nat) :=
  let v := finish m-(sheet m).measure z 0
  if z (ray m) then backward m v else forward m (length m-v)

theorem readout {p : Place} (h : Valid p) : read (row p) p.mass=report p := by
  have a : finish p.mass-age p=p.left := by have := (window h).2.2.1;unfold age;omega
  rw [read,Stop.live_read _ (live h),a,(trigger h).1]
  cases p with
  | out m k =>
    simp only [Place.mass,Place.left,Place.side,report,Bool.false_eq_true,if_false]
    rw [Nat.sub_sub_self h.2]
  | back m v => rfl

theorem flag {p : Place} (h : Valid p) :
    let c := report p
    let bit := row p (ray p.mass+2)
    ((c.pc=.evenX ∨ c.pc=.oddX) → bit=decide (c.x=0)) ∧
    (c.pc=.testY → bit=decide (c.y=0)) := by
  dsimp only
  rw [(trigger h).2.1]
  cases p with
  | out m k =>
    have a := h.2
    simp only [report,forward,Place.left]
    unfold length at *
    (repeat' split) <;> simp [decide_eq_decide] <;> omega
  | back m v =>
    simp only [report,backward,Place.left]
    (repeat' split) <;> simp [decide_eq_decide] <;> omega

inductive Command where
  | more
  | start
  | copy (correction : Bool)
  deriving DecidableEq, Repr

def watch (z : Row) (m : Nat) : Command :=
  if done z m then
    if z (ray m) then .start else .copy (choose z m)
  else .more

def select (m : Nat) : Command → Nat
  | .copy b => route m b
  | _ => m

/-- Reconstruct the launch coefficient from its block and the
freshly written selector. This also handles the opposite launch. -/
def dial (m : Nat) (b : Bool) := 4*(3*m/2)+2*b.toNat

theorem normal (m : Nat) : dial m (odd m)=6*m := by
  by_cases b : m%2=1 <;> simp [dial,odd,b] <;> omega

def delay (m : Nat) : Command → Nat
  | .more => 1
  | .start => period m-length m
  | .copy b =>
    let n := route m b
    low n+(finish n-(2*n+b.toNat))-(dial m b*period m+finish m)

def expect : Place → Command
  | .out m k => if k=length m then .copy (odd m) else .more
  | .back _ v => if v=0 then .start else .more

theorem observed {p : Place} (h : Valid p) : watch (row p) p.mass=expect p := by
  rw [watch,(trigger h).2.2.2,(trigger h).1]
  cases p with
  | out m k =>
    have a := h.2
    by_cases e : k=length m
    · have b : choose (row (.out m (length m))) m=odd m :=
        (decision h.1).2.2.2.2.2
      simp [expect,e,Place.side,Place.left,Place.mass,b]
    simp [expect,e,Place.side,Place.left,show ¬length m-k=0 by omega]
  | back m v => simp [expect,Place.side,Place.left]

theorem route_live {p : Place} (h : Valid p) :
    let w := watch (row p) p.mass
    select p.mass w=(next p).mass ∧ delay p.mass w=cost p := by
  dsimp only
  rw [observed h]
  have b := limits (mass h)
  cases p with
  | out m k =>
    simp only [Place.mass] at b
    have a := h.2
    by_cases e : k=length m
    · simp [e,next,expect,returnTo,grow,delay,normal,cost,time,base,age,Place.side,
        Place.mass,Place.left,select]
    simp [e,next,expect,delay,cost,time,base,age,Place.side,Place.mass,Place.left,select]
    omega
  | back m v =>
    simp only [Place.mass] at b
    have a := h.2
    by_cases e : v=0
    · simp [e,next,entry,expect,delay,cost,time,base,age,Place.side,Place.mass,
        Place.left,select,split_time h.1]
      omega
    simp [e,next,expect,delay,cost,time,base,age,Place.side,Place.mass,Place.left,select]
    omega

def follow (s : Row × Nat) : Row × Nat :=
  let w := watch s.1 s.2
  (frame s.1 (delay s.2 w), select s.2 w)

theorem advance {p : Place} (h : Valid p) :
    follow (row p,p.mass)=(row (next p),(next p).mass) := by
  simp only [follow,(route_live h).1,(route_live h).2,(step h).2.2]

theorem turn {m : Nat} (h : 0<m) :
    let z := row (test m)
    watch z m=.copy (odd m) ∧ watch (erased m) m=.more ∧
      lag m<delay m (watch z m) ∧
      select m (.copy (!choose z m))≠select m (watch z m) := by
  have v : Valid (test m) := ⟨h,Nat.le_refl _⟩
  have a : watch (row (test m)) m=.copy (odd m) := by
    change watch (row (test m)) (test m).mass=_
    rw [observed v]
    simp [test,expect]
  have t : lag m<cost (test m) := by
    have e := relay h
    rw [cost,show next (test m)=returnTo (grow m) (odd m) by simp [test,next]]
    omega
  refine ⟨a,?_,?_,?_⟩
  · have b : erased m (ray m)=false := by
      have e : ray m<tip (sheet m) := (Stop.Wave.marker (sheet m) 0).1.1.order
      rw [erased,Pulse.Socket.replace,if_neg (by omega)]
      exact (decision h).1
    rw [watch,done,b,(cancelled h).2.1];rfl
  · change lag m<delay (test m).mass (watch (row (test m)) (test m).mass)
    rw [(route_live v).2]
    exact t
  dsimp only
  rw [a,(decision h).2.2.2.2.2]
  cases odd m <;> simp [select,route]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
