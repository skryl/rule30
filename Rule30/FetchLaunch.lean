import Rule30.FetchSeed

/-!
Fifteen ordinary ticks prepare the whole stream. Thereafter each
312 ticks consume one pair while preserving all later pairs.
-/
namespace Rule30.Fetch
open Packet Plan.Packed

private theorem drop4 {r : Row} {i : Int} {n a : Nat} (h : Has r i (4+n) a) :
    Has r (i+4) n (a >>> 4) := by
  intro j hj
  rw [Nat.testBit_shiftRight,h _ (by omega)]
  congr 1
  omega

local instance (p : Pair → Prop) [∀ d, Decidable (p d)] :
    Decidable (∀ d, p d) :=
  decidable_of_iff (∀ a b : Bool, p (a,b))
    ⟨fun h d => h d.1 d.2, fun h a b => h (a,b)⟩

private theorem start (s : Bool) (d : Pair) :
    agree 462 (evolve (join 1 458 (raw d) (header s)) 15 >>> 4)
      (join 1 458 (code d) (state s))=true := by decide +revert +kernel

private theorem other (f d : Pair) :
    agree 458 (evolve (join 1 458 (raw f) (raw d)) 15 >>> 4)
      (code f)=true := by decide +revert +kernel

theorem launch (s : Bool) (p : Tape) : Ready (run (seed s p) 15) 19 s p := by
  have first : Has (seed s p) (-458) (458+38) (join 1 458 (raw (p 0)) (header s)) :=
    (packet s p 0).append (m:=38) (b:=header s) (reg s p)
  have z := drop4 (first.after (m:=4+462) 15 (by decide))
  have part := Has.split (n:=458) (m:=4) (a:=code (p 0)) (b:=state s)
    (z.replace (Nat.le_refl _) (start s (p 0)))
  refine ⟨part.2,?_⟩
  intro k
  cases k with
  | zero => exact part.1
  | succ k =>
    have pair := (packet s p (k+1)).append (m:=458) (b:=raw (p k))
      (by rw [show edge (k+1)-458+↑(458:Nat)=edge k-458 by unfold edge;omega]
          exact packet s p k)
    have e := drop4 (pair.after (m:=4+458) 15 (by decide))
    rw [show reader.start 19 (k+1)=edge (k+1)-458+↑(15:Nat)+4 by
      change (19:Int)-458*(↑(k+1)+1)=edge (k+1)-458+15+4
      unfold edge;omega]
    exact e.replace (Nat.le_refl _) (other _ _)

def clock (k : Nat) := 15+312*k
def index (k : Nat) := edge k+4+↑(clock k)
def eval (s : Bool) (p : Tape) (k : Nat) := reader.advance s p k
def skip (p : Tape) (k : Nat) : Tape := fun i => p (i+k)

theorem eval_step (s : Bool) (p : Tape) (k : Nat) :
    eval s p (k+1)=pick (p k) (eval s p k) := rfl

theorem orbit (s : Bool) (p : Tape) (k : Nat) :
    Ready (run (seed s p) (clock k)) (index k) (eval s p k) (skip p k) := by
  have h := (launch s p).run valid k
  rw [show reader.position 19 k=index k by
    change (19:Int)+↑k*((312:Int)-458)=index k
    unfold index edge clock;omega] at h
  rw [clock,run_add]
  exact h

theorem incoming {r : Row} {i : Int} {s : Bool} {p : Tape}
    (h : Ready r i s p) : r i=s := by
  have a := h.reg 0 (by decide)
  change (state s).testBit 0=_ at a
  rw [show i+↑(0:Nat)=i by omega] at a
  exact a.symm.trans (by cases s <;> decide)

end Rule30.Fetch
