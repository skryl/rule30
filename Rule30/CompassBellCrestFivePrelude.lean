import Rule30.CompassBellCrestFivePrevious

namespace Rule30.HiddenTile.Difference.Pivot.Five.Tail
open Restart (Bits)

def site (k : Nat) : Int := 6*↑k

def chain : Bits → Row
  | [] => Stock.seed false .a
  | b::bs => paint (site (b::bs).length) b (chain bs)

def board (q : Q) (bs : Bits) : Row := fun i =>
  if i<site bs.length then chain bs i else (word q).testBit (i-site bs.length).toNat

def Ready (x : Row) (q : Q) (bs : Bits) :=
  Strip x (site bs.length) 5 (word q) ∧ ∀i<site bs.length,x i=chain bs i

variable {x : Row} {q : Q} {bs : Bits} {b : Bool}

theorem built (q : Q) (bs : Bits) : Ready (board q bs) q bs := by
  refine ⟨?_,fun _ hi => if_pos hi⟩
  intro i hi
  rw [board,if_neg (by omega),show (site bs.length+↑i-site bs.length).toNat=i by omega]

theorem Ready.next (p : Ready x q (b::bs)) : Ready (run x 13) (move b q) bs := by
  have h := Prepared.next (show Prepared x (site (b::bs).length) q b (chain bs) from p)
  rw [show site (b::bs).length-6=site bs.length by unfold site;rw [List.length_cons];omega] at h
  exact h

theorem Ready.west (p : Ready x q bs) :
    Before x (site bs.length-13288) (-13288-1690*↑bs.length) := by
  induction bs generalizing x q with
  | nil =>
    intro i hi
    rw [p.2 _ (by unfold site;omega),chain]
    exact blank _ (by omega)
  | cons b bs ih =>
    have h := back (ih p.next)
    rw [show site (b::bs).length-13288=site bs.length-13288+6 by
      unfold site;rw [List.length_cons];omega,
      show -13288-1690*↑(b::bs).length= -13288-1690*↑bs.length-1690 by
        rw [List.length_cons];omega]
    exact h

theorem Ready.release (p : Ready x q bs) :
    Stock.Supply (run x (duration bs.length)) 0 false (execute q bs) := by
  induction bs generalizing x q with
  | nil =>
    have h := Stock.start false .a
    have w : ∀i<0,x i=Stock.seed false .a i := p.2
    refine ⟨p.1,?_,?_⟩
    · intro i hi
      change x _=_
      rw [w _ (by omega)]
      exact h.2.1 i hi
    intro i hi
    change x _=x _
    rw [w _ (by omega),w _ (by omega)]
    exact h.2.2 i hi
  | cons b bs ih =>
    rw [execute,show duration (b::bs).length=13+duration bs.length by
      unfold duration;rw [List.length_cons];omega,run_add]
    exact ih p.next

theorem Ready.forever (p : Ready x q bs) (k : Nat) :
    Stock.Supply (run x (duration bs.length+13*k)) (-6*↑k) false
      (Stock.orbit false (execute q bs) k) := by
  rw [run_add,show -6*↑k=0-6*↑k by omega]
  exact p.release.forever k

end Rule30.HiddenTile.Difference.Pivot.Five.Tail
