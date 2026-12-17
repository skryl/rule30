import Rule30.PentaTollSwiftWakeThirdScan

/-!
Tie each checked bit back to an actual cell of the same orbit.
After settlement the word 10010001101001011101111, read west
to east, can end in the inspected interval only at column 842424,
and there only at one phase modulo twenty.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
open ZeroReturn Carrier Packed
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4000

def mark (z : Row) (j : Int) := ∀ u : Nat,u≤22 → z (j-↑u)=want u

variable {x : Row} {k t : Nat}

theorem backwards {a b u v d s : Nat} {j : Int} (p : reverse a b d=(u,v)) (z : v≠0)
    (l : k<167) (r : At x j s (pair a b k)) : At x (j-↑d) s (pair u v k) := by
  induction d generalizing j a b with
  | zero =>
    rw [reverse,Prod.mk.injEq] at p
    simpa [p.1,p.2] using r
  | succ d ih =>
    rw [reverse] at p
    split at p
    next =>
      rw [show j-↑(d+1:Nat)=j-1-↑d by omega]
      apply ih p
      rw [preceding _ _ _ l]
      exact r.retreat
    next => exact (z (congrArg Prod.snd p).symm).elim

theorem Settled.row (g : Settled x) (l : k<167) :
    At x (842462-5044*↑k) 16846960 (pair Packed.high Packed.low k) := by
  induction k with
  | zero => rw [finish]; exact g.2.2
  | succ k ih =>
    have h := backwards checked (by decide +kernel) (show k<167 by omega) (ih (by omega))
    rwa [join _ (by omega),show (842462:Int)-5044*↑k-↑(5044:Nat)=842462-5044*↑(k+1:Nat) by omega] at h

theorem Settled.follow (g : Settled x) (l : k<167) (d : Nat) :
    At x (842462-5044*↑k-↑d) 16846960 (pair (state d).a (state d).b k) := by
  induction d with
  | zero => rw [Int.natCast_zero,Int.sub_zero];exact g.row l
  | succ d ih =>
    rw [show (842462:Int)-5044*↑k-↑(d+1:Nat)=842462-5044*↑k-↑d-1 by omega]
    change At _ _ _ (pair (((state d).a|||(state d).b) ^^^ rot (state d).b) (state d).a k)
    rw [preceding _ _ _ l]
    exact ih.retreat

theorem Settled.occurrence (g : Settled x) (l : k<167) (e : 16846960≤t)
    (r : Nat) (v : r<5158) :
    mark (ray x t) (842461-5044*↑k-↑r) ↔ r=37 ∧ 20*k+t%20=7 := by
  rw [←find (show 20*k+t%20<3340 by omega) v]
  unfold mark Part
  apply forall_congr'
  intro u
  have z := (g.follow l (r+u)).1 t e
  change ray x t _=(cell (state (r+u)).a k).bit t at z
  rw [Packed.read,show (842462:Int)-5044*↑k-↑(r+u:Nat)-1=842461-5044*↑k-↑r-↑u by omega] at z
  rw [z]

theorem Settled.word (g : Settled x) (e : 16846960≤t) {j : Int} (a : 0≤j) (b : j≤842461) :
    mark (ray x t) j ↔ j=842424 ∧ t%20=7 := by
  let k := min ((842461-j).toNat/5044) 166
  let r := (842461-j).toNat-5044*k
  have l : k<167 := by unfold k;omega
  have v : r<5158 := by unfold r k;omega
  have h := g.occurrence l e r v
  have i : (842461:Int)-5044*↑k-↑r=j := by unfold r k;omega
  rw [i] at h
  rw [h]
  unfold r k
  omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
