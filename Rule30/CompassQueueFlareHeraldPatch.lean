import Rule30.CompassQueueFlareHeraldSelect

/-! A distant multi-cell diagnostic at any phase of a wait.
It cannot affect the western boundary before the next complete
round. The entire eastern half-ray is retained on that round. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Herald
open Rounds (cycle walk waits edge)
open Fast (Top)
open Center.Reverse (word)
set_option Elab.async false

def patch (x : Row) (a : Int) (d w : Nat) : Row := fun j =>
  if j<a then x j else x j ^^ (w <<< d).testBit (j-a).toNat

def shift (i d w z : Nat) : Nat → Nat
  | 0 => walk z i ^^^ (w <<< d)
  | j+1 => Watched.tick (Rounds.edge (i+j)) (shift i d w z j)

def check (i r d w k : Nat) (b : Bool) (z : Nat) :=
  let y := shift i d w z r
  (cycle z%16==8) && (y%512==120) && waits (witness b) k y

variable {x : Row} {a : Int} {n t i r d w k m z : Nat} {b : Bool}

theorem identity : patch x a d 0=x := by
  funext j
  simp [patch,Nat.testBit_shiftLeft]

theorem plain (j : Int) (e : j<a+↑d) : patch x a d w j=x j := by
  rw [patch]
  split
  · rfl
  rw [Nat.testBit_shiftLeft,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]

theorem stable (j : Int) (e : j+↑t<a+↑d) :
    run (patch (run x i) a d w) t j=run x (i+t) j := by
  rw [run_add]
  apply light_cone
  exact fun q _ h => plain _ (by omega)

theorem follow (v : Armed x a) (h : Top x a z) (e : i+t≤11) (l : t≤d) :
    Top (run (patch (run x i) a d w) t) a (shift i d w z t) := by
  induction t with
  | zero =>
    have u := Rounds.path v h (show i≤11 by omega)
    intro j
    rw [run,patch,if_neg (by omega),u j,show (a+↑j-a).toNat=j by omega,
      shift,Nat.testBit_xor]
  | succ t ih =>
    rw [run,shift]
    apply Rounds.step _ (ih (by omega) (by omega))
    intro j hj
    rw [stable _ (by omega)]
    exact (v.prefix (i+t) (by omega)).1 j hj

theorem returns (v : Armed x a) (h : Top x a z) (e : i+r=11) (l : r+4≤d)
    (p : cycle z%16=8) : Armed (run (patch (run x i) a d w) r) a := by
  have g := v.rearmed ((Rounds.reading v h).trans p)
  rw [←e] at g
  constructor
  · intro j hj
    rw [stable _ (by omega)]
    exact g.1 j hj
  rw [←g.2]
  have eq (u : Nat) (j : Int) (b : j+↑u+↑r≤a+↑d) :
      word (run (patch (run x i) a d w) r) j u=word (run x (i+r)) j u := by
    induction u generalizing j with
    | zero => rw [word,word]
    | succ u ih => rw [word,word,stable _ (by omega),ih _ (by omega)]
  exact eq _ _ (by omega)

/-- Test the physical trajectory from the edit, including the partial first round. -/
theorem trial (n : Nat) (e : i+r=11) (l : r+10≤d) (u : 11*m+11≤1230)
    (q : waits (check i r d w k b) m (fuel true)=true) :
    Result (patch (run (board n true) (11*m+i)) (site n) d w) n (r+(11*k+31)) b := by
  obtain ⟨z,p,v,h,_⟩ := Rounds.through (Coupler.FlareMark.ready n true) (Coupler.FlareMark.top n true) q
  simp only [check,Bool.and_eq_true,beq_iff_eq] at p
  rw [run_add]
  apply Result.lift (selected (returns v h e (by omega) p.1.1)
    (follow v h (by omega) (by omega)) p.1.2 p.2)
  · intro j hj y
    unfold Port.pulse Port.phase Port.raw at y
    rw [stable _ (by omega),stable _ (by omega),stable _ (by omega),stable _ (by omega),
      ←run_add] at y
    exact (Coupler.FlareMark.catchAt n).2 _ (by omega) y
  intro j hj
  have g := (v.prefix (i+j) (by omega)).1.quiet (by unfold site;omega) (by unfold site;omega)
  unfold lit
  rw [stable _ (by unfold site;omega),stable _ (by unfold site;omega),
    stable _ (by unfold site;omega),stable _ (by unfold site;omega)]
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Herald
