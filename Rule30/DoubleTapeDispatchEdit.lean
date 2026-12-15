import Rule30.DoubleTapeDispatchGate

/-! The selected register is live state. Changing it on one opening
reverses this register at all subsequent openings. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
open Ruler
set_option Elab.async false

def site (j : Int) (q : Bool) := j+pivot q-14
def active (y : Row) (j : Int) (q : Bool) := y (site j q) ^^ q
def edit (y : Row) (j : Int) (q : Bool) :=
  Direction.Cascade.force y (site j q) (!y (site j q))

variable {x y : Row} {j : Int} {q p : Bool} {k : Nat}

theorem active.first (y : Row) (j : Int) : active y j false=first y j := by
  rw [active,site,show j+pivot false-14=j+261 by simp [pivot];omega,Bool.xor_false]
  rfl

theorem active.second (y : Row) (j : Int) : active y j true=second y j := by
  rw [active,site,show j+pivot true-14=j+274 by simp [pivot];omega,Bool.xor_true]
  rfl

theorem edit.atSite (y : Row) (j : Int) (q : Bool) :
    active (edit y j q) j q=(!active y j q) ∧
    ∀ u≠site j q, edit y j q u=y u := by
  refine ⟨?_,fun u ne => if_neg ne⟩
  rw [active,edit,Direction.Cascade.force,if_pos rfl,active]
  cases q <;> cases y (site j _) <;> decide

theorem Dual.selected (h : Dual y j q p) : active y j q=p := by
  cases q with
  | false => rw [active.first,h.1.1];rfl
  | true => rw [active.second,h.1.2.1];rfl

theorem selected (f : Fits x j (pivot q+1) (packet q p)) :
    active (frame x 7) j q=p := by
  have := pivot.bounds q
  have val : ((lamp q p).testBit (pivot q-14) ^^ q)=p := by cases q <;> cases p <;> decide
  rw [active,site,show j+pivot q-14=j+↑(pivot q-14:Nat) by omega,read f _ _ (by omega)]
  exact val

private theorem shield (f : Fits y j 291 (lamp q p)) : y (site j q-1)=false := by
  have := pivot.bounds q
  rw [site,show j+pivot q-14-1=j+↑(pivot q-15:Nat) by omega,f _ (by omega)]
  cases q <;> cases p <;> decide

theorem deck.flipped (h : deck x j k q p) :
    let y := frame (edit (opening x k) (edge j k) q) 1
    Tail y (edge j k-16) ∧ Fits y (edge j k-16) (pivot q+1) (packet q p) := by
  let a := edge j k
  let z := opening x k
  let y := edit z a q
  have bounds := pivot.bounds q
  have before : frame z 1=frame x (8*(k+1)) := by
    rw [show z=frame x (8*k+7) from rfl,←Ruler.add,show 8*k+7+1=8*(k+1) by omega]
  have next := h.next
  rw [deck,←before,show edge j (k+1)=a-16 by unfold a edge;omega] at next
  have low (i : Int) (hi : i<a-16+pivot q) : frame y 1 i=frame z 1 i := by
    apply light_cone
    intro u _ _
    exact (edit.atSite z a q).2 u (by unfold site;omega)
  have top : frame y 1 (a-16+pivot q)=(!frame z 1 (a-16+pivot q)) := by
    have clean : z (site a q-1)=false := shield h.present
    rw [tick,tick,show a-16+pivot q+1=site a q-1 by unfold site;omega,
      show a-16+pivot q+2=site a q by unfold site;omega]
    unfold y
    rw [(edit.atSite z a q).2 _ (by unfold site;omega),(edit.atSite z a q).2 _ (by omega),
      clean,edit,Direction.Cascade.force,if_pos rfl]
    simp
  constructor
  · intro n
    apply (next.1 n).copy
    · intro i _ hi
      exact low i (by omega)
    have guard := next.1.head.2
    rw [show a-16-16+17=a-16+1 by omega] at guard
    exact (low _ (by omega)).trans guard
  intro i hi
  by_cases lt : i<pivot q
  · exact (low (a-16+i) (by omega)).trans ((next.2 i (by omega)).trans (shared _ _ _ i lt))
  rw [show i=pivot q by omega]
  exact top.trans ((congrArg Bool.not ((next.2 _ (by omega)).trans (pattern q (!p)).2.1)).trans
    ((Bool.not_not _).trans (pattern q p).2.1.symm))

theorem deck.reverse (h : deck x j k q p) (t : Nat) :
    let y := edit (opening x k) (edge j k) q
    active (frame y (8*t)) (edge (edge j k) t) q=(!cycle p t) := by
  dsimp only
  cases t with
  | zero =>
    rw [Nat.mul_zero,Ruler.origin,show edge (edge j k) 0=edge j k by unfold edge;omega,
      (edit.atSite _ _ _).1,h.gates.selected,cycle]
  | succ t =>
    obtain ⟨a,b⟩ := h.flipped
    rw [show 8*(t+1)=1+8*t+7 by omega,Ruler.add,Ruler.add,
      show edge (edge j k) (t+1)=edge (edge j k-16) t by unfold edge;omega,cycle,Bool.not_not]
    exact selected (retain a (by have := pivot.bounds q;omega) b t)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
