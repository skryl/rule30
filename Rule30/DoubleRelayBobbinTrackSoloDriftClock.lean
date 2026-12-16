import Rule30.DoubleRelayBobbinTrackSolo
import Rule30.DoubleRelayBobbinTrackRetrySparseFlight

/-! Invisible transport delays. A second aperture recovers one bit of delay per command at the same stationary site. The next aperture needs only those bits. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Drift
open Locator.Probe (east field)
open Retry.Sparse hiding answer prior date

/-- The unknown extra displacement is P times an arbitrary finite
sequence of bits in octal. It need never be announced to the receiver. -/
def Allowed (d : Nat) := ∀n,d/2^(3*n)%8≤1

def wait (p : CTS.Program) (d : Nat) := (Queue.panel p).P*d
def offset (p : CTS.Program) (d : Nat) := wait p d+east p
def row (p : CTS.Program) (d : Nat) (w : Word) := field p (offset p d) w
def seen (p : CTS.Program) (d : Nat) (w : Word) := column (run (row p d w) (wait p d))

def sentinel (p : CTS.Program) (n : Nat) := tick p (east p) (3*n)
def data (p : CTS.Program) (n : Nat) := Solo.date p (east p) n

variable {p : CTS.Program} {w : Word} {d n j : Nat}

theorem schedule (p : CTS.Program) (n : Nat) :
    sentinel p n<data p n ∧ data p n<sentinel p (n+1) :=
  ⟨Nat.add_lt_add_left (Queue.Diagonal.rising p (by omega)) _,
   Nat.add_lt_add_left (Queue.Diagonal.rising p (by omega)) _⟩

theorem spread (p : CTS.Program) (d n : Nat) :
    wait p d+data p n=Solo.date p (offset p d) n := by
  unfold data Solo.date tick offset
  omega

theorem stream (p : CTS.Program) (d : Nat) (w : Word) :
    run (row p d w) (wait p d)=seat (east p) ((Queue.panel p).stream (Queue.launch 0 w+d)) := by
  rw [row,field,Origin.evolve,Queue.encoded,Queue.install,Queue.Panel.deck,←(Queue.panel p).clock]
  funext i
  change run ((Queue.panel p).stream (Queue.launch 0 w)) (wait p d) (i- -↑(offset p d))=
    run ((Queue.panel p).stream (Queue.launch 0 w)) (wait p d) (i- -↑(east p)+↑(wait p d))
  rw [offset]
  congr 1
  omega

theorem shift (p : CTS.Program) (d n : Nat) (w : Word) :
    seen p d w (data p n)=column (field p (offset p d) w) (Solo.date p (offset p d) n) := by
  unfold seen row
  rw [column,←run_add,spread]
  rfl

theorem compare {u : Word} {r b : Nat} (p : CTS.Program)
    (l : Queue.launch 0 w+d=Queue.launch 0 u+r+2^j*b) :
    (seen p d w (tick p (east p) j) ^^ seen p r u (tick p (east p) j))=decide (b%2=1) := by
  unfold seen
  rw [stream,stream,l]
  have h (i : Int) (e : i> -↑(tick p (east p) j)) :
      seat (east p) ((Queue.panel p).stream (Queue.launch 0 u+r+2^j*b)) i =
        seat (east p) ((Queue.panel p).stream (Queue.launch 0 u+r)) i := by
    have := index_at p (east p) j
    exact (Queue.panel p).periodic _ _ _ _ (by omega)
  rw [Queue.Diagonal.intercept _ h,seat,seat,index_at,(Queue.panel p).stride]
  cases (Queue.panel p).stream (Queue.launch 0 u+r) ((Queue.panel p).tap j) <;> cases decide (b%2=1) <;> rfl

/-- The unused address 3n carries the next displacement bit, including
while the input is being consumed. -/
theorem reveal (p : CTS.Program) (d n : Nat) (w : Word) :
    (seen p d w (sentinel p n) ^^
      seen p (d%2^(3*n)) (w.take n) (sentinel p n))=decide (d/2^(3*n)%2=1) := by
  have b : Queue.body w=Queue.body (w.take n)+2^(3*n)*Queue.body (w.drop n) := by
    by_cases l : n≤w.length
    · have u := Queue.append (w.take n) (w.drop n)
      rwa [List.take_append_drop,List.length_take,Nat.min_eq_left l] at u
    rw [List.take_of_length_le (by omega : w.length≤n),
      List.drop_eq_nil_of_le (by omega : w.length≤n),Queue.body,Nat.mul_zero,Nat.add_zero]
  have l : Queue.launch 0 w+d = Queue.launch 0 (w.take n)+d%2^(3*n)+
      2^(3*n)*(Queue.body (w.drop n)+d/2^(3*n)) := by
    rw [Queue.formula,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,b,Nat.mul_add]
    have := Nat.mod_add_div d (2^(3*n))
    omega
  rw [sentinel,compare p l,show (Queue.body (w.drop n)+d/2^(3*n))%2=d/2^(3*n)%2 by
    have := Queue.twice (w.drop n);omega]

theorem low (p : CTS.Program) (d n : Nat) (w : Word) :
    seen p d w (data p n)=seen p (d%2^(3*(n+1))) w (data p n) := by
  let j := 3*n+1
  have b : 2^(3*(n+1))=2^j*4 := by rw [show 3*(n+1)=j+2 by unfold j;omega,Nat.pow_add]
  have l : Queue.launch 0 w+d=Queue.launch 0 w+d%2^(3*(n+1))+
      2^j*(4*(d/2^(3*(n+1)))) := by
    rw [←Nat.mul_assoc,←b,Nat.add_assoc,Nat.mod_add_div]
  have t := compare p l
  rw [decide_eq_false (by omega : 4*(d/2^(3*(n+1)))%2≠1)] at t
  change seen p d w (tick p (east p) j)=seen p (d%2^(3*(n+1))) w (tick p (east p) j)
  exact Bool.eq_iff_iff.mpr (by cases e : seen p d w (tick p (east p) j) <;> cases h : seen p (d%2^(3*(n+1))) w (tick p (east p) j) <;> simp_all)

end Drift

end Rule30.DoubleRelay.Bobbin.Track.Solo
