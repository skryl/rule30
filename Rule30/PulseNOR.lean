import Rule30.PulseMemory

/-!
Every 1950 ticks the literal NOR of two cells is written 518 stationary
sites left. Its address is the first operand of the next NOR. The
other operand is a raw payload supplied two sites further left.
-/
namespace Rule30.Rotor.Front.Pulse.Nor
open Ruler

abbrev Payload := Nat → Bool

def program (b : Payload) : Program := fun k =>
  if k%2=0 then some (b (k/2)) else none

def result (b : Payload) (x : Bool) : Nat → Bool
  | 0 => x
  | n+1 => !(result b x n || b n)

def start (b : Payload) (x : Bool) := initRow (program b) x
def atSite (n : Nat) : Int := -2456-518*n

theorem even (b : Payload) (n : Nat) : program b (2*n)=some (b n) := by
  rw [program,if_pos (by omega),show 2*n/2=n by omega]

theorem odd (b : Payload) (n : Nat) : program b (2*n+1)=none := by
  rw [program,if_neg (by omega)]

theorem reduce (b : Payload) (x : Bool) (n : Nat) :
    value (program b) x (2*n)=result b x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,value,value,odd,even,ih]
    rfl

theorem duration (b : Payload) (n : Nat) : cost ticks (program b) (2*n)=1950*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,cost,cost,odd,even,ih,
        show ticks (some (b n))=780 by rfl,show ticks none=1170 by rfl];omega

theorem distance (b : Payload) (n : Nat) : cost width (program b) (2*n)=2468*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,cost,cost,odd,even,ih,
        show width (some (b n))=991 by rfl,show width none=1477 by rfl];omega

theorem location (b : Payload) (n : Nat) : site (program b) (2*n)=atSite n := by
  rw [site,duration,distance,atSite];omega

variable {b c : Payload} {x : Bool} {y : Row}

theorem literal (a : Active (program b) 0 x y) (n : Nat) :
    run y (1950*n) (atSite n)=result b x n ∧
    run y (1950*n) (atSite n-2)=b n ∧
    run y (1950*n+780) (atSite n-211)=(result b x n || b n) := by
  have u := observe a (2*n)
  rw [duration,location,reduce,even] at u
  have v := (observe a (2*n+1)).1
  rw [site,cost,cost,even,show ticks (some (b n))=780 by rfl,
      show width (some (b n))=991 by rfl,duration,distance,value,even,reduce,
      show (-2456:Int)-↑(2468*n+991:Nat)+↑(1950*n+780:Nat)=atSite n-211 by unfold atSite;omega] at v
  exact ⟨u.1,u.2.1,v⟩

theorem feedback (a : Active (program b) 0 x y) (n : Nat) :
    run y (1950*(n+1)) (atSite (n+1))=
      !(run y (1950*n) (atSite n) || run y (1950*n) (atSite n-2)) := by
  rw [(literal a _).1,(literal a _).1,(literal a _).2.1,result]

theorem compute (b : Payload) (x : Bool) (n : Nat) :
    run (start b x) (1950*n) (atSite n)=result b x n :=
  (literal (b:=b) (initial _ _) n).1

theorem stored (b : Payload) (x : Bool) (n : Nat) :
    run (start b x) (1950*n) (atSite n-2)=b n :=
  (literal (b:=b) (initial _ _) n).2.1

theorem physical (x : Bool) (n : Nat) (same : ∀ m, m≠n → b m=c m) (j : Int) :
    run (start c x) (1950*n) j=
      if j=atSite n-2 then c n else run (start b x) (1950*n) j := by
  have eq (i : Nat) (v : i≠2*n) : program b i=program c i := by
    rw [program,program]
    split
    · rw [same _ (by omega)]
    rfl
  have z := physical_one x (fun i lo => eq i (by omega)) (even b n) (even c n)
    (fun i lo => eq i (by omega)) j
  rw [duration,location] at z
  exact z

theorem tails (x : Bool) (m l : Nat) (pos : 0<l) (rep : ∀ n, m≤n → b (n+l)=b n) :
    eventuallyRepeats (start b x) ∧ ∀ j, 19≤j → start b x j=false := by
  refine ⟨(initial (program b) x).periodic (2*m) (2*l) (by omega) ?_,blank _ _⟩
  intro n lo
  rw [program,program,show (n+2*l)%2=n%2 by omega,
      show (n+2*l)/2=n/2+l by omega,rep _ (by omega)]

end Rule30.Rotor.Front.Pulse.Nor
