import Rule30.ForwardLoomSpurBits
import Rule30.CompassQueueLampMark

/-! A moving reader asks for one cell per command of the original
blank-tail Queue orbit. Its two natural numbers track elapsed time
and the extent ever written. It never compares them for emptiness. -/
namespace Rule30.ForwardLoom.Spur.Walker
open HiddenTile.Ivy
open Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Weave.Counter (Program)
set_option Elab.async false

structure Hands where
  elapsed : Nat
  extent : Nat

def sample (p : CTS.Program) (x : Row) (k : Nat) (s : Hands) : Bool :=
  (panel p).after x (s.elapsed+skip (3*k) false) ((panel p).tap (3*k+1))

def advance (p : CTS.Program) (k : Nat) (s : Hands) (b : Bool) : Hands :=
  let v := production p (3*k) b
  ⟨s.elapsed+(skip (3*k) b+2^s.extent*body v),s.extent+3*v.length⟩

def hands (p : CTS.Program) (m : Nat) (x : Row) : Nat → Hands
  | 0 => ⟨0,3*m⟩
  | k+1 =>
    let s := hands p m x k
    advance p k s (sample p x k s)

def signal (p : CTS.Program) (m : Nat) (x : Row) : Bits :=
  fun k => sample p x k (hands p m x k)

def time (p : CTS.Program) (m : Nat) (x : Row) (k : Nat) :=
  (panel p).P*((hands p m x k).elapsed+skip (3*k) false)

def site (p : CTS.Program) (m : Nat) (x : Row) (k : Nat) :=
  (panel p).tap (3*k+1)+(time p m x k : Int)

theorem cell (p : CTS.Program) (m : Nat) (x : Row) (k : Nat) :
    signal p m x k=run x (time p m x k) (site p m x k) := rfl

theorem later (p : CTS.Program) (m : Nat) (x : Row) (k : Nat) :
    time p m x k<time p m x (k+1) := by
  apply Nat.mul_lt_mul_of_pos_left _ ((panel p).e.positive _)
  have d : skip (3*k) false<skip (3*(k+1)) false := by
    rw [skip,skip,if_neg (by decide),if_neg (by decide),Nat.mul_succ,
      Nat.pow_succ 2 (3*k),Nat.pow_succ 2 (3*k+3),Nat.pow_add 2 (3*k) 3]
    have := Nat.two_pow_pos (3*k)
    omega
  rw [hands,advance]
  dsimp only
  omega

variable (p : CTS.Program) (w : Word)
def obeys (k : Nat) (s : Hands) :=
  launch 0 w+s.elapsed=launch (3*k) (line p w k) ∧ s.extent=limit (3*k) (line p w k)

theorem reads {s : Hands} {k : Nat} (h : obeys p w k s) :
    sample p ((code p).row w) k s=heads p w k := by
  rw [sample,encoded,Rotor.Front.Pair.Compass.Queue.install,Panel.deck,Panel.clock,←Nat.add_assoc,h.1]
  apply Bool.eq_iff_iff.mpr
  rw [Lamp.head,heads]
  cases line p w k with
  | nil => simp
  | cons b t => simp

theorem symbols (k : Nat) (b : Bool) (t : Word) (e : line p w k=b::t) :
    line p w (k+1)=t++production p (3*k) b := by
  have h : phase p (3*k)=Fifo.cursor p k := by
    apply Fin.ext
    change 3*k/3%p.size=k%p.size
    rw [show 3*k/3=k by omega]
  rw [Fifo.tick,e,production,h]
  cases b <;> simp [Fifo.takeOne,Fifo.table]

theorem keeps {s : Hands} {k : Nat} (h : obeys p w k s) (b : Bool) (t : Word)
    (e : line p w k=b::t) : obeys p w (k+1) (advance p k s b) := by
  rcases h with ⟨a,d⟩
  rw [e] at a d
  rw [consLimit] at d
  rw [obeys,symbols p w k b t e,Nat.mul_succ,advance]
  dsimp only
  rw [←Nat.add_assoc,a,d]
  refine ⟨(crossed p (3*k) b t).2,?_⟩
  rw [limit,limit,List.length_append]
  omega

theorem follows (k : Nat) (e : line p w k≠[]) :
    obeys p w k (hands p w.length ((code p).row w) k) := by
  induction k with
  | zero => exact ⟨rfl,(Nat.zero_add _).symm⟩
  | succ k ih =>
    have n : line p w k≠[] := by
      intro h
      exact e (by rw [Fifo.tick,h];rfl)
    obtain ⟨b,t,u⟩ := List.exists_cons_of_ne_nil n
    rw [hands]
    rw [reads _ _ (ih n),heads,u]
    exact keeps p w (ih n) b t u

theorem true_bit (k : Nat) (e : line p w k≠[]) :
    signal p w.length ((code p).row w) k=heads p w k :=
  reads p w (follows p w k e)

variable {n : Nat}

def stream (q : Program (Fin n)) (s : Two.Config (Fin n)) :=
  signal (Binary.source q) (Binary.input q s).length (Binary.row q s)

theorem exact (q : Program (Fin n)) (s : Two.Config (Fin n)) :
    detects (control n) (stream q s) ↔ Halts (Two.step q) (Two.stopped q) s :=
  exact_bits q s _ (true_bit (Binary.source q) (Binary.input q s))

end Rule30.ForwardLoom.Spur.Walker
