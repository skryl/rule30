import Rule30.DrumPitchLogicIntakeBeaconOrbit

/-! An eventually periodic western tail and three literal inputs.
A fixed word has its first occurrence at each of infinitely many
stations, next to the chosen gate output. At any one station we
can replace just that output and send its new value to all later
stations, still with a first-arrival guarantee. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Beacon
open DrumMirror.Rail (Held shift shifted)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

variable (f : Ternary.Gate)

def loader : Update := fun u => mk (!(Ternary.applyBit (Ternary.table f) u)) true

def script : Supply.Script
  | 0 => slot 2 (loader f)
  | _+1 => cmd 11

def source : Pair.Source := ⟨script f,by
  intro j
  cases j with
  | zero => rw [script,slotLength (by decide)];decide
  | succ j => rw [script];decide⟩

theorem continuation (j m : Nat) :
    Supply.tape (script f) (j+1) m=stock m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => rw [Supply.tape,script,ih,stock]

variable (a c d : Bool) (tail : Row)

def row := (Ternary.path f).row (source f) a c d tail
def base := (Ternary.path f).base (source f) a c d tail

theorem initial : Ready (stepBy (base f a c d tail) 448) false (f a c d) := by
  intro m
  have z := ((Ternary.path f).transfer (source f) a c d tail (m+1)).1
  change Held (stepBy (base f a c d tail) 408) (Supply.tape (script f) 0 (m+1))
    20 (entry (Ternary.output (Ternary.branch (Ternary.table f)) a c d)) at z
  rw [Supply.tape,script,continuation f 0] at z
  have t := ((Stage.logic 2 (by decide) (loader f)).execute (ys:=stock m) z).1
  rw [←stepBy_add] at t
  rw [Flow,(encoding _).1,(Logic.packet _).1]
  change Held _ _ 20 (entry (mk (!(Ternary.applyBit (Ternary.table f)
    (Ternary.output (Ternary.branch (Ternary.table f)) a c d))) true)) at t
  rw [Ternary.lookup] at t
  exact t

theorem launch : Station (run (row f a c d tail) 17472) (-8071) (f a c d) := by
  have z : shift (run (row f a c d tail) 17472) (-(-8071)) =
      stepBy (base f a c d tail) 448 := by
    funext i
    rw [place,row,Fold.row,shift,shifted,shift,base]
    exact East.sameSite (by omega) (by omega)
  rw [Station,z]
  exact initial f a c d tail

def site (k : Nat) := -8071-36*(k:Int)
def tick (k : Nat) := 17472+78*k

def Law (x : Row) (b : Bool) (k : Nat) :=
  First x (site k) 449 (tick k) b ∧
  ∀v n,First (EdgeTrain.put (run x (tick k)) (site k+19) v)
    (site (k+n)) 1 (78*n) v

theorem law (k : Nat) : Law (row f a c d tail) (f a c d) k := by
  have h := launch f a c d tail
  refine ⟨firstReport (l:=224) h k,?_⟩
  intro v n
  have z := (h.advance k).write v
  rw [←run_add] at z
  rw [show site (k+n)=site k-36*(n:Int) by unfold site;omega]
  simpa only [Nat.mul_zero,Nat.zero_add] using firstReport (l:=0) (x:=EdgeTrain.put (run (row f a c d tail) (tick k)) (site k+19) v)
    (s:=site k) z n

/-- The same initial background realizes all eight assignments,
all receiver distances, and every later single-cell rewrite. -/
theorem literal :
    ∃x : Row,Rotor.Front.Pulse.eventuallyRepeats x ∧ (∀i,8581≤i → x i=tail i) ∧
      ∀a c d,let y := EdgeTrain.put (EdgeTrain.put (EdgeTrain.put x 15 a) 54 c) 92 d
        ∀k,Law y (f a c d) k := by
  let s := source f
  refine ⟨(Ternary.path f).row s false false false tail,
    periodic (l:=224) (launch f false false false tail),
    (Ternary.path f).exterior s false false false tail,?_⟩
  intro a c d
  dsimp only
  rw [Fold.put]
  exact law f a c d tail

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Beacon
