import Rule30.CopperGuardThreadRail

/-!
Actual moving bits. At every launch below the panel cut the
head selects one of two complementary traces on its moving ray.
No phase guard is needed to propagate the selected bit.
-/
namespace Rule30.Copper.GuardThread.Rail
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Binary (age body)
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Ruler (frame)
open GuardFork (Socket)

open Queue.Flare.Focus.Path (state live)
open Queue.Binary (State Move parse)

variable (r : Rail) (w : Word)

def stamp := Queue.Binary.elapsed r.prog w
def tick (i : Nat) := r.stride*r.stamp w i
def emitter (i t : Nat) := r.clock.tap (i+1)-r.station+↑t
def sample (i d : Nat) := run (r.row w) (r.tick w i+d) (r.emitter i (r.tick w i+d))
def reference (i d : Nat) :=
  frame (r.clock.row (GuardBatch.bias r.clock r.K+2^i)) d (r.clock.tap (i+1))

theorem advance (i : Nat) (h : live r.prog w (i+1)) :
    let c := r.sender w
    let t := r.stamp w i
    let z := state r.prog w i
    State c z t ∧ parse c r.socket.width (c.row t) i z.tape=true ∧
      ∃ k, 0<k ∧ (∀ d, Move c (Queue.Fast.shape r.prog) (c.row t) d ↔ d=k) ∧
        t+k=r.stamp w (i+1) ∧ State c (CTS.next z) (t+k) :=
  Queue.Binary.move (r.loaded w) rfl h

theorem earlier {i k : Nat} (h : live r.prog w k) (l : i<k) : r.tick w i<r.tick w k :=
  Nat.mul_lt_mul_of_pos_left (Queue.Binary.earlier (r.loaded w) rfl h l) r.positive

theorem absolute (i : Nat) (h : live r.prog w i) :
    age 0 w+r.stamp w i=age i (state r.prog w i).tape :=
  (Queue.Binary.reaches (c:=r.sender w) rfl h).2.1

theorem suffix (i : Nat) (h : live r.prog w i) (a : i≤r.K) (x : Int)
    (l : r.clock.tap (i+1)≤x) :
    frame (r.seed w) (r.tick w i) x=
      r.clock.row (GuardBatch.bias r.clock r.K+r.p*age i (state r.prog w i).tape) x := by
  have u : r.socket.ray≤x := by
    rcases Nat.eq_or_lt_of_le a with e|v
    · rw [e] at l;exact l
    exact Int.le_trans (Int.le_of_lt (r.clock.decreasing (Nat.succ_lt_succ v))) l
  rw [Ruler.same (r.above w) _ _ u,tick,stride,Nat.mul_assoc]
  change frame (r.clock.row (r.entry w)) (r.clock.P*(r.p*r.stamp w i)) x=_
  rw [←r.clock.add,entry,Nat.add_assoc,←Nat.mul_add,r.absolute _ _ h]

theorem movie (i : Nat) (h : live r.prog w i) (a : i≤r.K)
    (b : Bool) (u : Word) (e : (state r.prog w i).tape=b::u) (d : Nat) :
    r.sample w i d=(r.reference i d ^^ (!b)) := by
  change frame ((GuardCompact.encoding r.lodge).row w) _
      (r.clock.tap (i+1)-GuardCompact.station r.lodge)=_
  rw [GuardCompact.physical,Ruler.add]
  change frame (frame (r.seed w) (r.tick w i)) d _=_
  rw [Ruler.same (r.suffix w i h a) _ _ (Int.le_refl _),e]
  obtain ⟨z,f,g⟩ := GuardBatch.factor i r.p r.legal b u
  rw [f,←Nat.add_assoc]
  let t := GuardBatch.bias r.clock r.K+2^i
  have p := r.clock.periodic t (i+1) z
  have q := r.clock.stride t (i+1) z
  cases b
  · rw [g,show decide ((!false).toNat=1)=true from rfl,Bool.xor_true] at q
    have y : Rightmost (r.clock.row (t+2^(i+1)*z)) (r.clock.row t) (r.clock.tap (i+1)) := by
      refine ⟨?_,p⟩;rw [q];simp
    rw [Bool.not_false,Bool.xor_true]
    exact Bool.eq_not_of_ne (Ruler.front y d).1
  rw [g,show decide ((!true).toNat=1)=false from rfl,Bool.xor_false] at q
  rw [Bool.not_true,Bool.xor_false]
  apply Ruler.same (a:=r.clock.tap (i+1)) _ _ _ (Int.le_refl _)
  intro x l
  by_cases u : x=r.clock.tap (i+1)
  · rw [u];exact q
  exact p _ (by omega)

theorem oriented : r.reference r.K 0=true := by
  rw [reference,Ruler.origin]
  unfold GuardBatch.bias
  split
  · assumption
  rename_i a
  rw [Nat.add_comm,Bool.eq_not_of_ne (r.clock.front _ _).1]
  simp [GuardBatch.read] at a
  rw [a];rfl

theorem latch : run (r.seed w) r.socket.tick (r.socket.port+31)=
    r.clock.row (GuardBatch.bias r.clock r.K+r.p*(age 0 w+r.D)) (r.clock.tap (r.K+1)) := by
  apply Eq.trans (Copper.fit (r.original w) r.socket.ray r.socket.tick).2
  change frame (r.clock.row (r.entry w)) (r.clock.P*(r.p*r.D)) _=_
  rw [←r.clock.add,entry,Nat.mul_add,Nat.add_assoc]
  rfl

theorem east {u : Word} (i : Nat) (l : i≤r.K+1) (e : age 0 w=age 0 u+2^i) :
    Rightmost (r.seed w) (r.seed u) (r.clock.tap i) := by
  have a : r.socket.ray≤r.clock.tap i := by
    rcases Nat.eq_or_lt_of_le l with rfl|v
    · exact Int.le_refl _
    exact Int.le_of_lt (r.clock.decreasing v)
  have g : r.entry w=r.entry u+2^i*r.p := by
    rw [entry,entry,e,Nat.mul_add,Nat.mul_comm r.p (2^i),Nat.add_assoc]
  constructor
  · rw [r.above _ _ a,r.above _ _ a,original,original,g,r.clock.stride,decide_eq_true r.odd]
    simp
  intro x h
  rw [r.above _ _ (by omega),r.above _ _ (by omega),original,original,g]
  exact r.clock.periodic _ _ _ _ h

end Rule30.Copper.GuardThread.Rail
