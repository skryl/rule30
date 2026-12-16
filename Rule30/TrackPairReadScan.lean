import Rule30.TrackPairRead
import Rule30.CompassQueueState

/-! The physical pair latch has four states. Keep the first nonzero
observation over a predetermined range ending beyond the second
possible tap. The proof uses calibrated taps only as witnesses. -/
namespace Rule30.TrackPairRead
open Rotor.Front.Pair.Compass
open Queue (Panel)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

abbrev Pair := Bool × Bool
def pick (x y : Row) (r : Int) : Nat → Pair
  | 0 => (false,false)
  | k+1 =>
    let c := pick x y r k
    if c.1 || c.2 then c else (x (r-k-1),y (r-k-1))

def size (q : Panel) (j : Nat) := 2*(q.P*2^(j+2))
def observe (q : Panel) (x : Row) (j : Nat) :=
  pick (a q x j) (b q x j) q.source (size q j)

variable {i r : Int} {x y : Row} {n : Nat} {u v : Bool}

theorem before (e : first r x y i u v) (h : i<r-n) :
    pick x y r n=(false,false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have q := e.2.2.2.2 (r-n-1) (by omega) (by omega)
    rw [pick,ih (by omega),q.1,q.2]
    rfl

theorem latch (e : first r x y i u v) (h : r-n≤i) : pick x y r n=(u,v) := by
  induction n with
  | zero => have := e.1;omega
  | succ n ih =>
    rw [pick]
    by_cases z : r-n≤i
    · rw [ih z]
      have w : (u || v)=true := by rw [Bool.or_eq_true];exact e.2.1
      simp only [w,if_true]
    rw [before e (by omega),show r-n-1=i by omega,e.2.2.1,e.2.2.2.1]
    rfl

theorem far (q : Panel) (j d : Nat) (h : d≤2) : q.source-(size q j:Int)≤q.tap (j+d) := by
  have g := q.geometry (j+d)
  have b := (q.e.bounds (q.i+(j+d))).2
  rw [HeadContact.Train.spacing,Nat.pow_add 2 q.i,←Nat.mul_assoc q.e.period] at b
  have p : q.e.period*2^q.i=q.P := rfl
  rw [p] at b
  have a := Nat.mul_le_mul_left q.P (Nat.pow_le_pow_right (by decide : 0<2) (by omega : j+d≤j+2))
  unfold size
  unfold Tally.Board.distance at g
  omega

theorem observed (q : Panel) (j : Nat) (w : Word) :
    observe q (q.deck j w) j=code w.head? := by
  let d := if w.head?=some true then 1 else 2
  exact latch (answer q j w) (far q j d (by unfold d;split <;> omega))

theorem distinct : ∀a b : Option Bool,code a=code b ↔ a=b := by
  rintro (_|(_|_)) (_|(_|_)) <;> decide

theorem halts (q : Panel) (j : Nat) (w : Word) :
    observe q (q.deck j w) j=(true,false) ↔ w=[] := by
  rw [observed]
  change code w.head?=code none ↔ _
  rw [distinct]
  simp

theorem command {p : CTS.Program} (j : Nat) (w : Word) :
    (observe (Queue.panel p) (Queue.install p j w) j=(true,false)) ↔
      ∃t,Queue.Event p.size (Queue.data p).length (Queue.install p j w) true t := by
  rw [Queue.install,halts]
  constructor
  · rintro rfl
    exact ⟨_,(Queue.last p j _ _).mpr ⟨rfl,rfl⟩⟩
  rintro ⟨t,h⟩
  cases w with
  | nil => rfl
  | cons c w =>
    have u := ((Queue.step p j c w _ _).mp h).1
    contradiction

end Rule30.TrackPairRead
