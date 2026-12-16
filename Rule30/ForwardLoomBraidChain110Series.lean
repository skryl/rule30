import Rule30.ForwardLoomBraidChain110Pins

/-! One fixed control half-line for any finite or infinite stream.
The answer in the regenerated station is the physical first input
of the next gate. The other two inputs are supplied by the stream. -/
namespace Rule30.ForwardLoom.Braid.Chain110
open Scan (rule110)
open Routing.Op (LeftEq Pins preserve)

structure Plan where
  b : Nat → Bool
  c : Nat → Bool

def Plan.apply (p : Plan) (n : Nat) := instruction (p.b n) (p.c n)
def Plan.build (p : Plan) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => p.apply n (p.build (n+1) k)

def Plan.deck (p : Plan) (n : Nat) : Row := fun i =>
  if i<0 then p.build n ((-i).toNat/43+1) i else false
def Plan.seed (p : Plan) (a : Bool) (east : Row) : Row := fun i =>
  if i<0 then p.deck 0 i else if i<12 then (stored a).testBit i.toNat else east i

def Plan.value (p : Plan) (a : Bool) : Nat → Nat → Bool
  | _,0 => a
  | n,k+1 => rule110 (p.value a n k) (p.b (n+k)) (p.c (n+k))

def site (k : Nat) : Int := -17*↑k
def atTurn (x : Row) (k : Nat) := view (run x (26*k)) (site k)

theorem retain (p : Plan) (n : Nat) {x y : Row} {k : Nat} (h : Pins x k y) :
    Pins (p.apply n x) (43+k) (p.apply n y) := by
  rw [show 43+k=23+(20+k) by omega]
  exact preserve (safeMiddle (p.b n)) (preserve (safeLast (p.c n)) h)

theorem stable (p : Plan) (n a d : Nat) (j : Int)
    (l : j<0) (u : -j≤43*↑a) (v : -j≤43*↑d) :
    p.build n a j=p.build n d j := by
  induction a generalizing n d j with
  | zero => omega
  | succ a ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [Plan.build,Plan.build]
      have h : Pins (p.build (n+1) a) (43*min a d) (p.build (n+1) d) :=
        fun i z f => ih _ _ _ f (by omega) (by omega)
      apply retain p n h j _ l
      omega

theorem installed (p : Plan) (n : Nat) :
    LeftEq (p.deck n) (p.apply n (p.deck (n+1))) := by
  intro j l
  rw [Plan.deck,if_pos l,Plan.build]
  have h : Pins (p.build (n+1) ((-j).toNat/43)) (43*((-j).toNat/43)) (p.deck (n+1)) := by
    intro a u v
    rw [Plan.deck,if_pos v]
    exact stable _ _ _ _ _ v (by omega) (by omega)
  apply retain p n h j _ l
  omega

theorem again (x : Row) (k : Nat) : atTurn x (k+1)=next (atTurn x k) := by
  funext i
  rw [atTurn,next,atTurn,view_run,view,view,view,←run_add,site,site]
  congr 1 <;> omega

theorem Plan.follow (p : Plan) {x : Row} (a : Bool) (n k : Nat)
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
    exact regenerate (b:=p.b (n+k)) (c:=p.c (n+k)) (r.trans (installed p (n+k))) g

theorem Plan.runAll (p : Plan) (a : Bool) (e : Row) (k : Nat) :
    let x := atTurn (p.seed a e) k
    LeftEq x (p.deck k) ∧ Holds x (p.value a 0 k) := by
  have h : Holds (p.seed a e) a := by
    intro i l
    simp [Plan.seed,show ¬((i:Int)<0) by omega,show (i:Int)<12 by omega]
  have g := p.follow a 0 k (fun _ l => if_pos l) h
  rwa [Nat.zero_add] at g

theorem Plan.observe (p : Plan) (a : Bool) (e : Row) (k : Nat) :
    let x := p.seed a e
    run x (26*k) (site k+11)=p.value a 0 k ∧
    run x (26*k+9) (site k+1)=p.b k ∧
    run x (26*k+21) (site k-9)=p.c k ∧
    run x (26*k+26) (site k-6)=p.value a 0 (k+1) := by
  obtain ⟨l,h⟩ := p.runAll a e k
  obtain ⟨f,g,r,_,z⟩ := ordinary (b:=p.b k) (c:=p.c k) (l.trans (installed p k)) h
  have d := z.pin
  rw [next,view] at d
  rw [atTurn,view_run,view,←run_add] at g r d
  dsimp only
  rw [Plan.value,Nat.zero_add]
  exact ⟨f,g,r,d⟩

theorem Plan.replaced (p : Plan) (a : Bool) (e : Row) (k r : Nat) (u v w : Bool) :
    let x := atTurn (p.seed a e) k
    let y := atTurn (altered x u v w) r
    LeftEq y (p.deck (k+1+r)) ∧ Holds y (p.value (rule110 u v w) (k+1) r) := by
  obtain ⟨l,h⟩ := p.runAll a e k
  obtain ⟨_,_,_,f,g⟩ := substitute (b:=p.b k) (c:=p.c k)
    (l.trans (installed p k)) h u v w
  exact p.follow _ _ r f g

end Rule30.ForwardLoom.Braid.Chain110
