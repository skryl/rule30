import Rule30.ForwardLoomBlinkLayout
import Rule30.ForwardLoomDialFamily

/-! A single signed panel for all balanced inputs of Dial
and the Ratio comparison. Its rate uses just the balanced
reference dates at this length. -/
namespace Rule30.SparseTag.Ratio.Blink
open ForwardLoom.Blink (plan controls Mount)
open ForwardLoom.Glass (root ref)
open ForwardLoom.Dial (compile series seriesClear seriesAt sound)
open ForwardLoom.Lens (factor confirmed)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare

variable (n : Nat)

def script := controls program (plan target)
def panel := ref program script (index n)
def rows := series (Dial.negative n) (2*(n+1)+1)
def selected := compile (panel n) (address n+1) (rows n)
def rate := factor (selected n)
def value (e : Nat) :=
  (panel n).row (rate n*(e+age n)) ((panel n).tap (address n+1))

theorem valid : ForwardLoom.Dial.clear (rows n) (address n+1) := by
  unfold rows
  apply seriesClear
  · intro m l
    exact ⟨show 42*m+4+4≤address n+1 by unfold address index size;omega,
      Dial.sample n m (by omega)⟩
  intro i j h
  change 42*i+4<42*j+4
  omega

theorem on : value n (launch 0 (raw n true))=true := by
  let v := [false,false,false]++stream (Depth.arm ((3*half n+1)/2) false++
    Depth.group ((half n+1)/2))
  rw [value,arrival,show payload n=true::v from rfl,address]
  exact confirmed (panel n) ((root program).all script (index n+1) (index n) (by omega))
    v (selected n)

theorem off {m : Nat} (l : m≤2*(n+1)) : value n (launch 0 (Dial.silent n m))=false :=
  sound (panel n) (address n+1) (valid n) (Dial.negative n m)
    (seriesAt (Dial.negative n) (k:=2*(n+1)+1) (i:=m) (by omega))

theorem power : (panel n).P=(Focus.Path.seed program).P :=
  ((root program).header script (index n+1)).P

theorem dyadic : (panel n).P=2^28 := by rw [power];rfl

def ticks := 2^28*rate n*age n

def mount : Mount where
  ref := panel n
  exponent := 28
  power := dyadic n
  t := ticks n
  address := address n

def clock (e : Nat) := (mount n).clock (selected n) e
def source (e : Nat) := (mount n).source (rate n*e)
def code := Mount.encode (fun N => mount (scale N)) (fun N => selected (scale N))
  (ForwardLoom.Glass.right program)

theorem installed (w : Bits) (l : w.length=size n) :
    code.row w=(mount n).physical (factor (selected n)*launch 0 w) := by
  have h : Focus.origin (mount (scale w.length)).ref (ForwardLoom.Glass.right program) :=
    ForwardLoom.Lens.origin program script (index (scale w.length))
  have g := Mount.encoded (ForwardLoom.Glass.right program) (fun N => mount (scale N))
    (fun N => selected (scale N)) w h
  dsimp only at g
  rw [l,recovery] at g
  exact g

theorem encoded (w : Bits) (l : w.length=size n) :
    code.row w=(clock n (launch 0 w)).x :=
  (installed n w l).trans ((mount n).wrapper (selected n) (launch 0 w)).symm

theorem period (e : Nat) : (clock n e).P=2^28*rate n := by
  rw [clock,Mount.rateAt]
  change (panel n).P*rate n=_
  rw [dyadic]

theorem loaded (e : Nat) : (clock n e).Loaded program :=
  ((mount n).saved (selected n) e (Rotor.Front.Pair.Compass.Queue.Fast.shape program).sum).trans
    (ForwardLoom.Glass.literal program script (index n))

end Rule30.SparseTag.Ratio.Blink
