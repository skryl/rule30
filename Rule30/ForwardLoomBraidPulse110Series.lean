import Rule30.ForwardLoomBraidPulse110Turn

/-! Uniform clocks for an arbitrary mixed instruction stream. -/
namespace Rule30.ForwardLoom.Braid.Pulse110
open Scan (rule110)
open Routing.Op (LeftEq Pins preserve)

structure Plan where
  arm : Nat → Bool

def Plan.apply (p : Plan) (n : Nat) := (op (p.arm n)).load
def Plan.build (p : Plan) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => p.apply n (p.build (n+1) k)

def Plan.deck (p : Plan) (n : Nat) : Row := fun i =>
  if i<0 then p.build n ((-i).toNat/27+1) i else false
def Plan.seed (p : Plan) (a : Data) (east : Row) : Row := fun i =>
  if i<0 then p.deck 0 i else if i<8 then (stored a).testBit i.toNat else east i

def Plan.value (p : Plan) (a : Data) : Nat → Nat → Data
  | _,0 => a
  | n,k+1 => step (p.arm (n+k)) (p.value a n k)

def site (k : Nat) : Int := -9*↑k
def atTurn (x : Row) (k : Nat) := view (run x (18*k)) (site k)

theorem retain (p : Plan) (n : Nat) {x y : Row} {k : Nat} (h : Pins x k y) :
    Pins (p.apply n x) (27+k) (p.apply n y) := by
  exact preserve (safe (p.arm n)) h

theorem stable (p : Plan) (n a d : Nat) (j : Int)
    (l : j<0) (u : -j≤27*↑a) (v : -j≤27*↑d) :
    p.build n a j=p.build n d j := by
  induction a generalizing n d j with
  | zero => omega
  | succ a ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [Plan.build,Plan.build]
      have h : Pins (p.build (n+1) a) (27*min a d) (p.build (n+1) d) :=
        fun i z f => ih _ _ _ f (by omega) (by omega)
      apply retain p n h j _ l
      omega

theorem installed (p : Plan) (n : Nat) :
    LeftEq (p.deck n) (p.apply n (p.deck (n+1))) := by
  intro j l
  rw [Plan.deck,if_pos l,Plan.build]
  have h : Pins (p.build (n+1) ((-j).toNat/27)) (27*((-j).toNat/27)) (p.deck (n+1)) := by
    intro a u v
    rw [Plan.deck,if_pos v]
    exact stable _ _ _ _ _ v (by omega) (by omega)
  apply retain p n h j _ l
  omega

theorem again (x : Row) (k : Nat) : atTurn x (k+1)=next (atTurn x k) := by
  funext i
  rw [atTurn,next,atTurn,view_run,view,view,view,←run_add,site,site]
  congr 1 <;> omega

theorem Plan.follow (p : Plan) {x : Row} (a : Data) (n k : Nat)
    (l : LeftEq x (p.deck n)) (h : Holds x a) :
    LeftEq (atTurn x k) (p.deck (n+k)) ∧ Holds (atTurn x k) (p.value a n k) := by
  induction k with
  | zero =>
    have e : atTurn x 0=x := by funext i;simp [atTurn,site,view,run]
    rw [e]
    exact ⟨l,h⟩
  | succ k ih =>
    obtain ⟨r,g⟩ := ih
    rw [again,Plan.value]
    exact regenerate (u:=p.arm (n+k)) (r.trans (installed p (n+k))) g

theorem Plan.runAll (p : Plan) (a : Data) (e : Row) (k : Nat) :
    let x := atTurn (p.seed a e) k
    LeftEq x (p.deck k) ∧ Holds x (p.value a 0 k) := by
  have h : Holds (p.seed a e) a := by
    intro i l
    simp [Plan.seed,show ¬((i:Int)<0) by omega,show (i:Int)<8 by omega]
  have g := p.follow a 0 k (fun _ l => if_pos l) h
  rwa [Nat.zero_add] at g

theorem Plan.observe (p : Plan) (a : Data) (e : Row) (k : Nat) :
    let x := run (p.seed a e) (18*k)
    Data.mk (x (site k+7)) (x (site k+5)) (x (site k+4))=p.value a 0 k :=
  (p.runAll a e k).2.readout

theorem Plan.replaced (p : Plan) (a : Data) (e : Row) (k r : Nat) (s : Data) :
    let x := atTurn (p.seed a e) k
    let y := atTurn (next (pins x s)) r
    LeftEq y (p.deck (k+1+r)) ∧
      Holds y (p.value (step (p.arm k) s) (k+1) r) := by
  obtain ⟨l,h⟩ := p.runAll a e k
  obtain ⟨f,g⟩ := substitute (u:=p.arm k)
    (l.trans (installed p k)) h s
  exact p.follow _ _ r f g

end Rule30.ForwardLoom.Braid.Pulse110
