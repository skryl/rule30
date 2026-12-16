import Rule30.DoubleTapePentRadixThreePath

/-! A stream of checked control blocks drives one repeated station. A
new block may change its internal program and its number of live
contacts while preserving the period and alarm. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Station
open Recurrent (frame)
open Fir (view)
open Routing.Op (LeftEq)

def last (p : Control) (y : Row) := batch land (p.stage y)
def circuit (p : Control) (y : Row) := Launch (arm 5752 (last p y))
def Round (x : Row) (i : Value) (p : Control) (y : Row) := Packet x (circuit p y) i

section Turn
variable {x y : Row} {i : Value} {p : Control}

theorem Round.signal (g : Round x i p y) :
    Launched (start x) 5752 (label i) (last p y) := by
  obtain ⟨a,b⟩ := launch (y:=arm 5752 (last p y)) g
  exact ⟨by decide,a,b⟩

theorem Round.arrival (g : Round x i p y) :
    Packet (view (run x 59241) 4752) (p.stage y) (arrive (label i)) := by
  have v : Packet (frame (port (start x) 5752) 7) (p.stage y) (arrive (label i)) :=
    landed (y:=p.stage y) ⟨g.signal.receive.1,g.signal.receive.2⟩
  have e : frame (port (start x) 5752) 7=view (run x 59241) 4752 := by
    funext j
    rw [frame,port.actual,start,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rwa [e] at v

theorem Round.returns (g : Round x i p y) : Packet (run x period) y (p.next i) := by
  have h := p.checked.step (y:=y) (i:=i) g.arrival
  have e : frame (view (run x 59241) 4752) 792=run x period := by
    funext j
    rw [frame,Fir.view_run,←run_add,view,period]
    congr 1 <;> omega
  rwa [e] at h

end Turn

abbrev Program := Nat → Control
def maps (p : Program) : Feed := fun k => (p k).next
def build (p : Program) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => circuit (p n) (build p (n+1) k)

def deck (p : Program) (n : Nat) : Row := fun j =>
  if j<0 then build p n ((-j).toNat/69537+1) j else false

def Ready (x : Row) (p : Program) (n : Nat) (i : Value) := Packet x (deck p n) i
variable {x y : Row} {i : Value} {j : Int} {p : Program} {n : Nat}

theorem same (o : Control) (l : j<0) (h : ∀a,j+69537≤a → a<0 → x a=y a) :
    circuit o x j=circuit o y j := by
  rw [circuit,circuit,Launch,Launch]
  apply batchSame send outgoing l
  intro a b _
  change j+19*↑(25:Nat)≤a at b
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t u _
    rw [view,view]
    apply armSame 5752
    intro s q r
    apply batchSame land incoming r
    intro c d e
    change s+19*↑(7:Nat)≤c at d
    apply o.checked.west e
    intro k v w
    exact h k (by omega) w
  rfl

theorem stable (p : Program) (n a b : Nat) (j : Int)
    (l : j<0) (u : -j≤69537*↑a) (v : -j≤69537*↑b) :
    build p n a j=build p n b j := by
  induction a generalizing n b j with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [build,build]
      exact same _ l (fun _ _ q => ih _ _ _ q (by omega) (by omega))

theorem installed (p : Program) (n : Nat) : LeftEq (deck p n) (circuit (p n) (deck p (n+1))) := by
  intro i hi
  rw [deck,if_pos hi,build]
  apply same _ hi
  intro k l q
  rw [deck,if_pos q]
  exact stable _ _ _ _ _ q (by omega) (by omega)

theorem initial (p : Program) (i : Value) : Ready (pack (deck p 0) i) p 0 i := Holly.packed _ _

theorem Ready.round (g : Ready x p n i) : Round x i (p n) (deck p (n+1)) :=
  ⟨g.base.trans (installed p n),g.word⟩

theorem Ready.advance (g : Ready x p n i) :
    Ready (run x period) p (n+1) ((p n).next i) := g.round.returns

theorem Ready.after (g : Ready x p n i) (k : Nat) :
    Ready (orbit x k) p (n+k) (state (maps p) n i k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [orbit,Nat.mul_succ,run_add,state]
    exact ih.advance

end Rule30.HiddenTile.Holly.Home.Radix.Station
