import Rule30.ComplexityHistory
import Rule30.GridRevisitVisitThreeWind

/-!
Read the physical two-ray boundary of a suffix directly from an
unmodified Rule 30 orbit. The boundary word is stored latest tick
first, in the convention of fillTrace.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
open RingScan Carry
open Grid.Revisit.Visit.Three (drift)
open Ruler (frame)

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x y : Row} {r i j t n : Nat}

def Through (x y : Row) (r : Nat) := ∀ z : Int, -↑r≤z → x z=y z

def tail (x : Row) (r : Nat) : Tape := fun j => x (-↑(r+1+j:Nat))

def inlet (x : Row) (r : Nat) : Carry :=
  if x (-↑r) then hot else if x (-↑r+1) then warm else cold

theorem bit (x : Row) (r : Nat) : (inlet x r).bit=x (-↑r) := by
  unfold inlet
  cases x (-↑r) <;> cases x (-↑r+1) <;> rfl

theorem opened (x : Row) (r : Nat) :
    (inlet x r).opened=(x (-↑r) || x (-↑r+1)) := by
  unfold inlet
  cases x (-↑r) <;> cases x (-↑r+1) <;> rfl

theorem tick (x : Row) (r t : Nat) :
    tail (frame x (t+1)) r=fill (inlet (frame x t) r) (tail (frame x t) r) := by
  funext j
  match j with
  | 0 =>
    rw [fill,opened,tail,drift,tail,
      show -↑(r+1+0:Nat)+1= -↑r by omega,show -↑(r+1+0:Nat)+2= -↑r+1 by omega]
  | 1 =>
    rw [fill,bit,tail,drift,tail,tail,
      show -↑(r+1+1:Nat)+1= -↑(r+1+0:Nat) by omega,
      show -↑(r+1+1:Nat)+2= -↑r by omega]
  | j+2 =>
    rw [fill,push,tail,drift,tail,tail,tail,
      show -↑(r+1+(j+2):Nat)+1= -↑(r+1+(j+1):Nat) by omega,
      show -↑(r+1+(j+2):Nat)+2= -↑(r+1+j:Nat) by omega]

def history (x : Row) (r i : Nat) : Nat → Trace
  | 0 => []
  | n+1 => inlet (frame x (i+n)) r :: history x r i n

theorem span (x : Row) (r i n : Nat) : (history x r i n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history,List.length_cons,ih]

theorem receive (x : Row) (r i n : Nat) :
    tail (frame x (i+n)) r=fillTrace (history x r i n) (tail (frame x i) r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history,fillTrace,←Nat.add_assoc,tick,ih]

theorem offset (x : Row) (r i n : Nat) :
    history x r i n=history (frame x i) r 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history,history,Ruler.add,Nat.zero_add,ih]

theorem Through.time (h : Through x y r) (t : Nat) :
    Through (frame x t) (frame y t) r := Ruler.same h t

theorem Through.equal (h : Through x y r) (i n : Nat) :
    history x r i n=history y r i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := h.time (i+n)
    rw [history,history,ih,inlet,inlet,a (-↑r) (by omega),a (-↑r+1) (by omega)]

theorem extract (e : history x r i n=history x r j n) (l : t<n) :
    frame x (i+t) (-↑r)=frame x (j+t) (-↑r) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [history,history,List.cons.injEq] at e
    by_cases q : t=n
    · rw [q,←bit (frame x (i+n)) r,e.1,bit]
    exact ih e.2 (by omega)

/-- A low first suffix bit makes the second cell sensitive to the
literal last bit of the controller. -/
theorem immediate (h : tail x r 0=false) :
    tail (frame x 1) r 1=(tail x r 1 ^^ x (-↑r)) := by
  rw [show 1=0+1 by rfl,tick,Ruler.origin,fill,bit,h,Bool.false_or]

/-- A blank test suffix records the literal last controller bit at
the far end of the cone, after any positive duration. -/
theorem probe (h : tail x r=History.clear) (n : Nat) :
    tail (frame x (n+1)) r (2*n+1)=x (-↑r) := by
  have a : history x r 0 (n+1)=history x r 1 n ++ [inlet x r] := by
    induction n with
    | zero => simp only [history,Nat.zero_add,Ruler.origin,List.nil_append]
    | succ n ih =>
      rw [history,ih,history,List.cons_append,show 0+(n+1)=1+n by omega]
  have b := receive x r 0 (n+1)
  rw [Nat.zero_add,Ruler.origin,h,a,History.last] at b
  have e := (History.travels (History.initial (inlet x r)) (history x r 1 n)).2.1
  rwa [span,←b,bit] at e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
