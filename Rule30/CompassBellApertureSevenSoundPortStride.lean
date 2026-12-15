import Rule30.WatchHeadCanalPrime
import Rule30.CompassBellApertureSevenSoundPortLive

/-! A moving read head and the (empty, 11) table. An undisturbed
block presents 10. At a generated pair the displacement is zero.
One bit of the clock field distinguishes the two commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride

def program : CTS.Program := ⟨2,by decide,fun i=>if i.val=0 then [] else [true,true]⟩

/-- k complete pairs. At distance zero a running input regenerates 11. -/
def pairs : Nat → Bool → List Bool
  | 0,a => if a then [true,true] else []
  | 1,a => [true,a]
  | k+2,a => true::false::pairs (k+1) a

def left : Nat → Bool → List Bool
  | 0,a => [a]
  | k+1,a => false::pairs (k+1) a

def whole (k : Nat) (a : Bool) := CTS.initial program (pairs k a)
def half (k : Nat) (a : Bool) : CTS.Config program := ⟨⟨1,by decide⟩,left k a⟩

theorem first (k : Nat) (a : Bool) : pairs (k+1) a=true::left k a := by
  cases k <;> rfl

theorem pop (k : Nat) (a : Bool) : CTS.next (whole (k+1) a)=half k a := by
  unfold whole CTS.initial
  rw [first]
  change CTS.Config.mk _ (left k a ++ []) = _
  rw [List.append_nil]
  rfl

theorem append (k : Nat) (a : Bool) : CTS.next (half k a)=whole k a := by
  cases k with
  | zero => cases a <;> rfl
  | succ k => simp only [CTS.next,half,left,whole,CTS.initial];rfl

theorem recycle : CTS.next (whole 0 true)=half 0 true := rfl

theorem size (k : Nat) (a : Bool) : (pairs (k+1) a).length=2*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pairs,List.length_cons,List.length_cons,ih]
    omega

/-- Physical pins. Site b−2 is high on the second command. -/
def odd (x : Row) (b : Int) := x (b-2)
def head (x : Row) (b : Int) := x (b+6)
def vacant (x : Row) (b : Int) := !(x (b+4)) || x (b+2)
def localPair (x : Row) (b : Int) := x (b+7) || x (b+8)
def stay (x : Row) (b : Int) := if odd x b then !(x (b+5)) else localPair x b
def ticks (x : Row) (b : Int) : Nat :=
  if odd x b then (if stay x b then 2 else 28)
  else (if stay x b then 11 else 1649)
def move (x : Row) (b : Int) := if odd x b || stay x b then b else b+533
def empty (x : Row) (b : Int) := !(odd x b) && vacant x b
def writes (x : Row) (b : Int) := odd x b && head x b

/-- At a live pair the terminal bit is b+5. At a singleton it is b+6. -/
def wordHere (x : Row) (b : Int) :=
  if odd x b then [head x b]
  else if vacant x b then [] else [head x b,x (b+5)]

def stop (x : Row) (b : Int) :=
  if odd x b then !(x (b+5)) || x (b+11)
  else vacant x b || localPair x b

/-- A finite spatial read. The first marked station determines the
suffix. An incoming packet closes two units per pair, a lock one. -/
def expand (x : Row) (b : Int) (d : Nat) :=
  if d=0 then wordHere x b else
    let a := stay x (b+533*↑d) && !empty x (b+533*↑d)
    let k := if a then d else d/2
    if odd x b then left k a else pairs k a

def Reads (x : Row) (b : Int) (w : List Bool) :=
  ∃d : Nat, (∀ i : Nat, i<d → stop x (b+533*↑i)=false) ∧
    stop x (b+533*↑d)=true ∧ expand x b d=w

theorem Reads.unique {x : Row} {b : Int} {w z : List Bool}
    (a : Reads x b w) (h : Reads x b z) : w=z := by
  obtain ⟨i,g,r,rfl⟩ := a
  obtain ⟨j,f,s,rfl⟩ := h
  have l : ¬i<j := fun e=>Bool.false_ne_true ((f i e).symm.trans r)
  have q : ¬j<i := fun e=>Bool.false_ne_true ((g j e).symm.trans s)
  rw [show i=j by omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride
