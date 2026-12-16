import Rule30.TrackLyricWestStation

/-! Consecutive command pairs arrive at the origin in strict order.
Both measurements are raw Rule 30 observations. The controller uses
only the first when this contact resolves a high head. -/
namespace Rule30.TrackLyric.West.Station
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1100

abbrev Pair := Bool × Bool
def pair (p : CTS.Program) (s : Nat → Bool) (k : Nat) : Pair :=
  (s (time p (3*k+1)),s (time p (3*k+2)))
def sample (p : CTS.Program) (w : Word) := pair p (column ((Queue.code p).row w))

def read (p : CTS.Program) (k q : Nat) (r : Pair) : Option Bool :=
  if project p (3*k+1) (q+2^(3*k)) r.1 then
    if project p (3*k+2) (q+Queue.skip (3*k) false) r.2 then none
    else some false
  else some true

variable {p : CTS.Program} {w v : Word} {q i k d m : Nat}

theorem dates (p : CTS.Program) (k : Nat) :
    time p (3*k+1)<time p (3*k+2) ∧ time p (3*k+2)<time p (3*(k+1)+1) :=
  ⟨order p (by omega),order p (by omega)⟩

theorem strobe (p : CTS.Program) (h : q+(Queue.body w+1)=scale k v)
    (e : Queue.launch (3*k) v+d=2^i*m) :
    project p i (q+d) (column ((Queue.code p).row w) (time p i))=decide (m%2=1) := by
  have a : Queue.launch 0 w+(q+d)=2^i*m := by
    rw [Queue.formula,Nat.pow_zero,Nat.one_mul,←Nat.add_assoc,Nat.add_comm _ q,h,←launch,e]
  rw [Queue.encoded,Queue.install,Queue.Panel.deck,restore p ⟨_,a⟩]
  rw [(Queue.panel p).clock,a,(Queue.panel p).active]

theorem result (p : CTS.Program) (h : q+(Queue.body w+1)=scale k v) :
    read p k q (sample p w k)=v.head? := by
  unfold read sample pair
  cases v with
  | nil =>
    have a : Queue.launch (3*k) []+2^(3*k)=2^(3*k+1)*1 := by
      rw [Queue.vacant,Queue.repeated,Nat.mul_one]
    have b : Queue.launch (3*k) []+Queue.skip (3*k) false=2^(3*k+2)*1 := by
      rw [Queue.skip,if_neg (by decide),←Nat.add_assoc,a,Nat.mul_one,Queue.repeated,Nat.mul_one]
    rw [strobe p h a,strobe p h b]
    rfl
  | cons b v =>
    cases b
    · have f := Queue.pause (3*k) v
      have g : Queue.launch (3*k) (false::v)+Queue.skip (3*k) false=
          2^(3*k+2)*(2*(Queue.body v+1)) := by
        rw [Queue.pop,Queue.formula,Nat.pow_succ 2 (3*k+2),Nat.mul_assoc]
      rw [strobe p h f,strobe p h g,decide_eq_true (by omega),decide_eq_false (by omega)]
      rfl
    have a : Queue.launch (3*k) (true::v)+2^(3*k)=
        2^(3*k+1)*(4*(Queue.body v+1)) := by
      change Queue.launch (3*k) (true::v)+Queue.skip (3*k) true=_
      rw [Queue.pop,Queue.formula,Nat.pow_add 2 (3*k+1) 2,Nat.mul_assoc]
    rw [strobe p h a,decide_eq_false (by omega)]
    rfl

theorem genuine (o : opening p w k q) :
    read p k (q/period p) (sample p w k)=(line p w k).head? :=
  result p (measured o).2

end Rule30.TrackLyric.West.Station
