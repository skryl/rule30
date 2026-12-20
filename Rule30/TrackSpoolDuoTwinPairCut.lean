import Rule30.TrackSpoolDuoTwinPairBell
import Rule30.LampStopBankHigh

/-! A second instruction using the updated register. At the
end of the first bank, the parity of retained tokens is stored
in a single high bit. When the first count was nonzero, one
physical edit to that bit preserves the first decision and
reverses the second. -/
namespace Rule30.TrackSpool.Duo.Twins.Pair
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open LampStop
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 600000

def changed (q : Quad.Q) : Quad.Q := ⟨q.lo,!q.hi⟩
def stored (x : Row) (i j : Nat) :=
  Rule30.run x (Bank.High.tick i) (Bank.High.site (i+1+j) (j+1))
def altered (x : Row) (i j : Nat) := Bank.High.trial x (i+1+j) i (j+1)

theorem opposite (q : Quad.Q) (v : List Action) :
    Bank.scan (changed q) v=changed (Bank.scan q v) := by
  induction v generalizing q with
  | nil => rfl
  | cons h t ih =>
    have e : advance h (changed q)=changed (advance h q) := by simp [advance,changed]
    rw [Bank.scan,Bank.scan,e,ih]

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n)) {u v : Twin.Bank}
  {x : Row}

theorem cause (d : Ready p s.pc u v x) (a : Twin.Fit s u) (b : Twin.Fit s v)
    (l : ¬Two.stopped p s) (k : tested p s=false) :
    let m := count u v
    let A := altered x u.length v.length
    stored x u.length v.length=
        (down p s.pc && same p s.pc false && decide (Twin.value s (Twin.axis (p s.pc))-1=0)) ∧
    (∀j,A (Bank.High.tick u.length) j≠Rule30.run x (Bank.High.tick u.length) j ↔
      j=Bank.High.site m (v.length+1)) ∧
    read x m=pairValue p s ∧
    Bank.observed A m m 0=changed (pairValue p s) ∧
    (∀t,detector.fires (A t) ↔ t=Bank.date m ∧ stop p s.pc (changed (pairValue p s))=true) := by
  let D := Twin.axis (p s.pc)
  let F := same p s.pc
  let u' := front D (down p s.pc && F false) u
  let v' := flip (down p s.pc) F :: back D F v
  let f := stop p s.pc
  have y : ∀i<Bank.cut (u'++v').length,x i=Bank.board Bank.zero (u'++v') f i := by
    change ∀i<Bank.cut (slots p s.pc u v).length,x i=board p s.pc u v i
    rw [width]
    exact d
  have z : (Bank.scan Bank.zero u').lo=false := by
    rw [show u'=front D (down p s.pc && F false) u from rfl,firstValue a]
    exact k
  have e := Bank.High.gate Bank.zero u' v' f y z
  have r := Bank.High.reread Bank.zero u' v' f y z (by simp [v'])
  have j : Bank.scan ⟨false,!(Bank.scan Bank.zero u').hi⟩ v'=changed (pairValue p s) := by
    rw [←z]
    exact (opposite _ _).trans (congrArg changed
      ((Bank.join u' v' Bank.zero).symm.trans (run p s a b l)))
  have t : (u'++v').length=count u v := width p s.pc u v
  have o : u'.length=u.length := by simp [u',front]
  have q : v'.length=v.length+1 := by simp [v',back]
  dsimp only at e r
  rw [j,t,o,q] at e r
  refine ⟨?_,Bank.High.only _ _ _ _,(result p s d a b l).1,r,e.2⟩
  exact e.1.trans (congrArg Quad.Q.hi (firstValue a D (down p s.pc && F false)))

end Rule30.TrackSpool.Duo.Twins.Pair
