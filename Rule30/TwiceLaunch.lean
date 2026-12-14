import Rule30.TwiceSeed

/-!
At tick 15 if the low bit is zero, or tick 27 if it is one,
the higher stream has the same representation and the same
incoming borrow. No pulse or timing label is supplied later.
-/
namespace Rule30.Twice
open Packet Plan.Packed
open Diamond (Digits borrow)

private theorem drop4 {r : Row} {i : Int} {n a : Nat} (h : Has r i (4+n) a) :
    Has r (i+4) n (a >>> 4) := by
  intro j hj
  rw [Nat.testBit_shiftRight, h _ (by omega)]
  congr 1
  omega

private theorem start (u b : Bool) :
    agree 408 (evolve (join 1 404 (raw b) (header u)) (delay u) >>> 4)
      (join 1 404 (code b) (state true)) = true := by decide +revert +kernel

private theorem other (u a b : Bool) :
    agree 404 (evolve (join 1 404 (raw b) (raw a)) (delay u) >>> 4)
      (code b) = true := by decide +revert +kernel

theorem launch (u : Bool) (d : Digits) :
    Ready (run (seed u d) (delay u)) (4+↑(delay u)) true d := by
  have first : Has (seed u d) (-404) (404+62)
      (join 1 404 (raw (d 0)) (header u)) :=
    (packet u d 0).append (m:=62) (b:=header u) (reg u d)
  have z := drop4 (first.after (m:=4+408) (delay u) (by cases u <;> decide))
  have part := Has.split (n:=404) (m:=4) (a:=code (d 0)) (b:=state true)
    (z.replace (Nat.le_refl _) (start u (d 0)))
  constructor
  · rw [show 4+↑(delay u)= -404+↑(delay u)+4+↑(404:Nat) by omega]
    exact part.2
  intro k
  cases k with
  | zero =>
    rw [show reader.start (4+↑(delay u)) 0= -404+↑(delay u)+4 by
      change (4:Int)+↑(delay u)-404= -404+↑(delay u)+4;omega]
    exact part.1
  | succ k =>
    have pair := (packet u d (k+1)).append (m:=404) (b:=raw (d k))
      (by rw [show edge (k+1)-404+↑(404:Nat)=edge k-404 by unfold edge;omega]
          exact packet u d k)
    have e := drop4 (pair.after (m:=4+404) (delay u) (by cases u <;> decide))
    rw [show reader.start (4+↑(delay u)) (k+1)=edge (k+1)-404+↑(delay u)+4 by
      change (4:Int)+↑(delay u)-404*(↑(k+1)+1)=edge (k+1)-404+↑(delay u)+4
      unfold edge;omega]
    exact e.replace (Nat.le_refl _) (other u _ _)

def clock (k : Nat) := 264*k
def time (u : Bool) (k : Nat) := delay u+clock k
def index (u : Bool) (k : Nat) := edge k+4+↑(time u k)

theorem orbit (u : Bool) (d : Digits) (k : Nat) :
    Ready (run (seed u d) (time u k)) (index u k) (borrow d true k)
      (fun i => d (i+k)) := by
  have h := (launch u d).run valid k
  rw [carried,show reader.position (4+↑(delay u)) k=index u k by
    change (4:Int)+↑(delay u)+↑k*((264:Int)-404)=index u k
    unfold index time edge clock
    omega] at h
  rw [time,run_add]
  exact h

theorem incoming (u : Bool) (d : Digits) (k : Nat) :
    run (seed u d) (time u k) (index u k)=(!(borrow d true k)) := by
  have z := (orbit u d k).reg 0 (by decide)
  change (state (borrow d true k)).testBit 0=_ at z
  rw [show index u k+↑(0:Nat)=index u k by omega] at z
  exact z.symm.trans (by cases borrow d true k <;> decide)

end Rule30.Twice
