import Rule30.WatchHeadCanalCadenceLoop

/-! The same three independent rays also carry a fixed seven-phase
raw program. The repetition count on the lower-address side of
the clock comes from the length parameter. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence
open Compass.Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)

def sender (n k : Nat) (a b c : Bool) : Fast.Clock where
  x := Triple.board n a b c
  d := site n+71
  P := 32
  E := launch 0 (tape k a b c)
  B := fun j => witness (site n) (site n+71) (2^(5+j))
  H := Fast.Top.returns (k:=23) (Triple.installed n a b c)
    (by cases a <;> cases b <;> cases c <;> decide +kernel)
  L := by
    intro j
    have q := (lower (site n) 0 (Triple.fuel a b c)).changed (site n+71) (5+j)
    rw [Nat.pow_add] at q ⊢
    exact q

theorem dimensions : Fast.shape prog=[2,7,1,0,0,0,17] := rfl

set_option maxHeartbeats 2200000 in
private theorem raw : ∀ a b c : Bool,
    (List.ofFn fun i : Fin (Fast.raw prog).length =>
      (Ray.walk (Triple.roof a b c) 31).testBit (24+i.val))=Fast.raw prog := by decide +kernel

variable (n k : Nat) (a b c : Bool)

set_option maxRecDepth 4000 in
theorem loaded : (sender n k a b c).Loaded prog := by
  apply Eq.trans _ (raw a b c)
  unfold Fast.Clock.table
  congr 1
  funext i
  rw [←(Triple.installed n a b c).run 31 (24+i.val)]
  change Ruler.frame (Triple.board n a b c) 31 (site n+71+1+↑i.val)=_
  congr 1
  omega

theorem focus :
    let e := sender n k a b c
    e.tap 1=site n+62 ∧ e.tap 4=site n+53 ∧ e.tap 7=site n+48 := by
  intro e
  let f := Triple.sender n a b c
  have q (j : Nat) : e.tap j=f.tap j := by
    have p := e.change j
    have r := f.change j
    rcases Int.lt_trichotomy (e.tap j) (f.tap j) with t|t|t
    · exact False.elim (r.1 (p.2 _ t))
    · exact t
    exact False.elim (p.1 (r.2 _ t))
  rw [q,q,q]
  exact Triple.focus ..

private theorem cycle (n : Nat) (m : Nat) :
    Ray.walk (Triple.roof a b c) (32*(512*m))=Triple.roof a b c := by
  let f := Triple.sender n a b c
  have h : f.tap 8<site n+48 := by
    rw [←(Triple.focus n a b c).2.2]
    exact f.decrease 7
  apply Nat.eq_of_testBit_eq
  intro i
  rw [←(Triple.installed n a b c).run,←Triple.installed n a b c i]
  change f.row (512*m) (site n+48+↑i)=f.x (site n+48+↑i)
  have q (s : Nat) : f.row (256*s) (site n+48+↑i)=f.x (site n+48+↑i) := by
    induction s with
    | zero => rw [Nat.mul_zero,f.zero]
    | succ s ih =>
      rw [Nat.mul_succ]
      exact ((f.front _ 8).2 _ (by omega)).trans ih
  rw [show 512*m=256*(2*m) by omega,q]

theorem launchOrbit :
    Ray.walk 0x39d728f69 (32*launch 0 (tape k a b c))=Triple.roof a b c := by
  have e (z u d : Nat) : Ray.walk z (u+d)=Ray.walk (Ray.walk z u) d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [Nat.add_succ,Ray.walk,ih,Ray.walk]
  change Ray.walk _ (32*launch 0 (Triple.tape a b c++[false,false,false]++lap k))=_
  rw [List.append_assoc,added,Nat.add_comm _ (launch _ _),Nat.mul_add,e,Triple.launchOrbit]
  rw [show 2^limit 0 (Triple.tape a b c)=512 by change 2^9=512;decide]
  exact cycle a b c 0 (body ([false,false,false]++lap k))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence
