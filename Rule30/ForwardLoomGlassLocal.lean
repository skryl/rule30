import Rule30.ForwardLoomGlassLimit

/-! The same three sites suffice on *arbitrary* rows that pass the
corresponding complete Queue parse. No promise on the rest of the row
or its history is necessary. This is a conditional test, not a clock
or a detector recognizing the time of a parse. -/
namespace Rule30.ForwardLoom.Glass
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch body formula twice)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus (age aged location)
open Rotor.Front.Pair.Compass.Pulse (Word)

theorem alike {x y : Row} {p : Int} (h : ∀i,p-2≤i → i≤p → x i=y i) :
    read x p=read y p := by
  rw [read,read,h p (by omega) (by omega)]
  congr 1
  apply h <;> split <;> omega

variable {c : Clock} {i : Nat} {f : Rule}

theorem span (c : Clock) (i : Nat) : c.tap (3*i+4)<slot c i-2 := by
  have h := spaced c i
  rw [slot,show 3*(i+1)+1=3*i+4 by omega] at h
  omega

theorem apart (i : Nat) (b : Bool) (v : Word) :
    launch (3*i) (b::v)=launch (3*i) [b]+2^(3*i+4)*(body v/2) := by
  rw [formula,formula,Nat.pow_add,Nat.mul_assoc,←Nat.mul_add,body,body,body]
  have := twice v
  congr 1
  omega

theorem Ready.atHead (h : Ready f c i) (b : Bool) (v : Word) :
    read (c.row (launch (3*i) (b::v))) (slot c i)=(b,f i b) := by
  rw [apart,←h b]
  apply alike
  intro z l _
  exact c.periodic _ _ _ z (by have := span c i;omega)

def Local (f : Rule) (c : Clock) (i : Nat) :=
  ∀(x : Row) (b : Bool) (v : Word), c.parse x (3*i) (b::v)=true →
    read x (slot c i)=(b,f i b)

theorem Ready.localAt (h : Ready f c i) (e : Nat) :
    Local f (age c e) i := by
  intro x b v k
  let a := launch (3*i) (b::v)
  let j := precision (3*i) (b::v)
  have l : c.tap j<slot c i-2 := by
    have w : 3*i+4<j := by unfold j precision;rw [List.length_cons];omega
    exact Int.lt_trans (c.decreasing w) (span c i)
  have d : slot c i≤c.d := by have := bound c i;omega
  have g := ((age c e).band x ((age c e).row ((age c e).offset a j)) j).mp k
  rw [aged,location,show e+(age c e).offset a j=a+2^j*(e+1) from
      (age c e).offset_age a j] at g
  rw [show slot (age c e) i=slot c i from location ..,←h.atHead b v]
  apply alike
  intro z u w
  exact (g z (by omega) (by change z≤c.d;omega)).trans
    (c.periodic a j (e+1) z (by omega))

theorem Local.fired (h : Local f c i) {n : Nat} {b : Bool} {v : Word}
    (e : c.E+n=launch (3*i) (b::v)) :
    read (c.row n) (slot c i)=(b,f i b) :=
  h _ b v ((c.parsed e ..).mpr ⟨rfl,rfl⟩)

theorem Local.physical (h : Local f c i) {n : Nat} {b : Bool} {v : Word}
    (e : c.E+n=launch (3*i) (b::v)) :
    read (run c.x (c.P*n)) (slot c i+↑(c.P*n:Nat))=(b,f i b) := by
  rw [←h.fired e,read,read,Clock.row,Ruler.frame,Ruler.frame]
  congr 2
  split <;> omega

end Rule30.ForwardLoom.Glass
