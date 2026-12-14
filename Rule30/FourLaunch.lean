import Rule30.FourSeed

/-!
Two consecutive timing choices. The low bit supplies a shift
of zero or twelve and the second bit adds zero or twenty-four.
The launch check covers every possible higher stream.
-/
namespace Rule30.Four
open Packet Plan.Packed
open Diamond (Digits borrow)
private theorem first (u v : Bool) :
    agree 456 (evolve (front u v) (Twice.delay u) >>> 4)
      (join 1 452 (timerCode v) 8)=true := by decide +revert +kernel

private theorem drop4 {r : Row} {i : Int} {n a : Nat} (h : Has r i (4+n) a) :
    Has r (i+4) n (a >>> 4) := by
  intro j hj
  rw [Nat.testBit_shiftRight,h _ (by omega)]
  congr 1
  omega

private theorem next (u b v : Bool) :
    agree 500 (evolve (join 1 500 (raw b) (timerRaw v)) (Twice.delay u) >>> 4)
      (code b)=true := by decide +revert +kernel

private theorem other (u a b : Bool) :
    agree 500 (evolve (join 1 500 (raw b) (raw a)) (Twice.delay u) >>> 4)
      (code b)=true := by decide +revert +kernel

theorem staged (u v : Bool) (p : Digits) :
    Staged (run (seed u v p) (Twice.delay u)) (-448+↑(Twice.delay u)) v p := by
  let t := Twice.delay u
  have z := drop4 ((head u v p).after (m:=4+456) t (by unfold t;cases u <;> decide))
  have pair := Has.split (n:=452) (m:=4) (a:=timerCode v) (b:=8)
    (z.replace (Nat.le_refl _) (first u v))
  rw [show (-452:Int)+↑t+4= -448+↑(Twice.delay u) by unfold t;omega] at pair
  refine ⟨pair.2,pair.1,?_⟩
  intro k
  rw [show reader.start (-448+↑(Twice.delay u)) k=edge k-500+↑t+4 by
    change (-448:Int)+↑(Twice.delay u)-500*(↑k+1)=edge k-500+↑t+4
    unfold t edge;omega]
  cases k with
  | zero =>
    have d := Has.split (n:=452) (m:=80) (a:=timerRaw v) (b:=header u) (head u v p)
    have a := (packet u v p 0).append (m:=452) (b:=timerRaw v) d.1
    have b := drop4 (a.after (m:=4+500) t (by unfold t;cases u <;> decide))
    exact b.replace (Nat.le_refl _) (next u _ _)
  | succ k =>
    have a := (packet u v p (k+1)).append (m:=500) (b:=raw (p k))
      (by rw [show edge (k+1)-500+↑(500:Nat)=edge k-500 by unfold edge;omega]
          exact packet u v p k)
    have b := drop4 (a.after (m:=4+500) t (by unfold t;cases u <;> decide))
    exact b.replace (Nat.le_refl _) (other u _ _)

theorem launch (u v : Bool) (p : Digits) :
    Ready (run (seed u v p) (beginAt u v)) (-448+↑(beginAt u v)) true p := by
  have h := (staged u v p).finish
  rw [beginAt,run_add,Int.natCast_add,← Int.add_assoc]
  exact h

def clock (k : Nat) := 324*k
def time (u v : Bool) (k : Nat) := beginAt u v+clock k
def index (u v : Bool) (k : Nat) := edge k+4+↑(time u v k)

theorem orbit (u v : Bool) (p : Digits) (k : Nat) :
    Ready (run (seed u v p) (time u v k)) (index u v k) (borrow p true k)
      (fun i => p (i+k)) := by
  have h := (launch u v p).run valid k
  rw [carried,show reader.position (-448+↑(beginAt u v)) k=index u v k by
    change (-448:Int)+↑(beginAt u v)+↑k*((324:Int)-500)=index u v k
    unfold index time edge clock;omega] at h
  rw [time,run_add]
  exact h

theorem incoming (u v : Bool) (p : Digits) (k : Nat) :
    run (seed u v p) (time u v k) (index u v k)=(!(borrow p true k)) := by
  have z := (orbit u v p k).reg 0 (by decide)
  change (Twice.state (borrow p true k)).testBit 0=_ at z
  rw [show index u v k+↑(0:Nat)=index u v k by omega] at z
  exact z.symm.trans (by cases borrow p true k <;> decide)

end Rule30.Four
