import Rule30.TrackChimeFrostFlightGaugeResult

/-! Read the nearest two relevant marks immediately upon arming.
Their separation may vary. The eastern one alone signals empty.
No phase estimate or phase comparison is needed. -/
namespace Rule30.TrackChime.Frost.Flight.Gauge.Split
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 500000

def east (i : Nat) := singleton.distance (3*i)
def west (i : Nat) := Ribbon.depth i

def Pair (x : Row) (e : Int) (i s : Nat) (q : List Nat) (a : Int) (v : Bool × Bool) :=
  ∃t d h p, Epoch x e i t d q ∧ t≤s ∧ q=h::p ∧
    a=e+↑s-↑h ∧ v=(cell x e s d,run x s a)

theorem order (i : Nat) : 0<east i ∧ east i<west i :=
  ⟨positive _,Sieve.strict singleton (by omega)⟩

theorem tap (w : Word) (r k : Nat) :
    cell (Ribbon.row w) (Ribbon.edge w) (2^r*k) (singleton.distance r)=decide (k%2=1) := by
  have z := Gauge.stride w 0 r k
  rw [Nat.zero_add,Ribbon.raw _ 0 _ (positive _),Ruler.origin,
    edgeSpark.2 _ (by have := positive r; omega),Bool.false_xor] at z
  exact z

variable {w u : Word} {i n : Nat} {b : Bool}

theorem clock (g : Online.At w i u n) :
    Arm w i n=2^(3*i)*(5+Snap.pack u) := by
  rw [Arm,g,Snap.beginTime,unitAt,Nat.mul_comm (2^(3*i)),Nat.add_mul 5,Nat.add_mul 1]
  omega

theorem stop (g : Online.At w i u n) :
    cell (Ribbon.row w) (Ribbon.edge w) (Arm w i n) (east i)=true ↔ u=[] := by
  rw [clock g,east,tap,decide_eq_true_eq]
  cases u with
  | nil => decide
  | cons b u => cases b <;> simp [Snap.pack,Snap.letter] <;> omega

theorem head (g : Online.At w i (b::u) n) :
    cell (Ribbon.row w) (Ribbon.edge w) (Arm w i n) (west i)=(!b) := by
  have h : ∃k,Arm w i n=2^(3*i+1)*k ∧ decide (k%2=1)=(!b) := by
    rw [clock g,Snap.pack,Nat.pow_succ]
    cases b
    · exact ⟨5+4*Snap.pack u,by rw [Nat.mul_assoc];congr 1;simp [Snap.letter];omega,
        decide_eq_true (by omega)⟩
    exact ⟨4+4*Snap.pack u,by rw [Nat.mul_assoc];congr 1;simp [Snap.letter];omega,
      decide_eq_false (by omega)⟩
  obtain ⟨k,h,y⟩ := h
  rw [h,west,Ribbon.depth,tap,y]

theorem literal (g : Online.At w i u n) (q : List Nat) (a : Int) (v : Bool × Bool) :
    Pair (Ribbon.row w) (Ribbon.edge w) i (Arm w i n) q a v ↔
      q=taps (3*i+1) ∧ a=Ribbon.edge w+↑(Arm w i n)-↑(east i) ∧
      v=(cell (Ribbon.row w) (Ribbon.edge w) (Arm w i n) (west i),
         cell (Ribbon.row w) (Ribbon.edge w) (Arm w i n) (east i)) := by
  constructor
  · rintro ⟨t,d,h,p,j,_,m,rfl,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := (schedule ..).mp j
    rw [taps,List.cons.injEq] at m
    rw [←m.1]
    exact ⟨rfl,rfl,rfl⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨_,_,east i,taps (3*i),(schedule ..).mpr ⟨rfl,rfl,rfl⟩,
    by have := (Gauge.clocked g).2;omega,rfl,rfl,rfl⟩

theorem decode (g : Online.At w i u n) {q : List Nat} {a : Int} {v : Bool × Bool}
    (p : Pair (Ribbon.row w) (Ribbon.edge w) i (Arm w i n) q a v) :
    Stencil.readPair v=u.head? ∧ (v.2=true ↔ u=[]) := by
  obtain ⟨_,_,rfl⟩ := (literal g ..).mp p
  refine ⟨?_,stop g⟩
  unfold Stencil.readPair;dsimp only
  cases u with
  | nil => rw [if_pos ((stop g).mpr rfl)];rfl
  | cons b u => rw [if_neg (mt (stop g).mp (by simp)),head g,Bool.not_not,List.head?_cons]

end Rule30.TrackChime.Frost.Flight.Gauge.Split
