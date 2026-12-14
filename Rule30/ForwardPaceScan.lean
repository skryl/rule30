import Rule30.ForwardPaceWalk

/-!
The reader has no table of coordinates. The opening blocks contain
one program bit each. Later blocks contain at most three requested
dates. The next block starts immediately after the current one.
-/
namespace Rule30.ForwardPace
open ForwardSlice
open Rotor.Front.Pair.Compass
open Queue (code panel data stop)
open Pulse (Word)
open CTS (Program)
open ForwardQueue (goal Within)

def scale (d : Nat) := Queue.budget d 1

def prep (d : Nat) (f : Source) : Source :=
  fun k t => window f (scale d*k) (scale d) k t

def initial (d : Nat) := scale d*(d+1)

def runFrom (r : Device) (f : Source) (m : Option Nat) :
    Stage → Nat → Nat → Nat → Bool
  | _,_,_,0 => false
  | s,k,b,n+1 =>
    let z := query r f m s k b
    z.2 || runFrom r f m z.1 (k+1) (b+width r s) n

def trial (size d : Nat) (f : Source) (m : Option Nat) (n : Nat) :=
  let r := load size d (prep d f)
  runFrom r f m (.waiting start) (d+1) (initial d) (n+1-(d+1))

def alarm (size d : Nat) (x : Row) (m : Option Nat) (n : Nat) :=
  trial size d (literal x (d+1)) m n

theorem firstBlock (d k t : Nat) (h : k≤d) :
    scale d*k≤date (scale d*k) (scale d) t ∧
      date (scale d*k) (scale d) t<initial d := by
  have u : 0<scale d := by
    unfold scale Queue.budget Tally.period HeadBoundary.power
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
      (Nat.two_pow_pos _)) (by decide)
  obtain ⟨a,b⟩ := inside (scale d*k) _ t u
  rw [←Nat.mul_succ] at b
  exact ⟨a,Nat.lt_of_lt_of_le b (Nat.mul_le_mul_left _ (Nat.succ_le_succ h))⟩

variable {p : Program} {w : Word} {f : Source} {s : Stage} {k : Nat}

theorem loaded (g : genuine p w f) :
    load p.size (data p).length (prep (data p).length f)=device p := by
  rw [←g.program]
  unfold load
  congr 1
  apply congrArg List.ofFn
  funext i
  have z : scale (data p).length=(panel p).P*2^0 := by
    rw [Nat.pow_zero,Nat.mul_one];exact ForwardSlice.period p
  rw [prep,z]
  have b := (boundary p 0).1
  unfold edge at b
  exact observed g (by omega : (data p).length-i.val<depth p 0) _ _

theorem serial (g : genuine p w f) (v : valid p s k)
    (m : Option Nat) (b n : Nat) :
    runFrom (device p) f m s k b n=scan (device p) f m s k n := by
  induction n generalizing k b s with
  | zero => rfl
  | succ n ih =>
    rw [runFrom,scan,record g v,ih (preserved g v m)]

theorem same (g : genuine p w f) (m : Option Nat) (n : Nat) :
    trial p.size (data p).length f m n=ForwardSlice.trial p.size (data p).length f m n := by
  rw [trial,ForwardSlice.trial,loaded g,g.program]
  have e : valid p (.waiting start) ((data p).length+1) :=
    Nat.le_of_lt (boundary p (start.head+1)).1
  exact serial g e _ _ _

theorem checked (p : Program) (w : Word) (m : Option Nat) (n : Nat) :
    alarm p.size (data p).length ((code p).row w) m n=true ↔
      ∃ k, depth p (3*k+2)≤n ∧
        goal m (iterateSource CTS.next (CTS.initial p w) k) := by
  have z : (↑(data p).length+1:Int)=stop p := rfl
  rw [alarm,z,same (current p w)]
  exact (current p w).checked _ _

theorem byDepth (p : Program) (w : Word) (m : Option Nat) (n : Nat) :
    alarm p.size (data p).length ((code p).row w) m (depth p (3*n+2))=true ↔
      Within m (CTS.initial p w) n := by
  have z : (↑(data p).length+1:Int)=stop p := rfl
  rw [alarm,z,same (current p w)]
  exact (current p w).byDepth _ _

end Rule30.ForwardPace
