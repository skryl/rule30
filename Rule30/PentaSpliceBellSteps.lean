import Rule30.PentaSpliceBellTag

/-! Each pair of CTS commands takes 65 ticks. The register cell
is the even head. Its immediate western neighbor one tick later is
the odd head. These identities include the last pair and every
combination of the diagnostic instruction toggles. -/
namespace Rule30.Penta.Splice.Bell.Tag
open Rule30.Two.Feedback.Five (Held packet)
open Rotor.Front.Pair.Compass.Queue.Flare
open CTS (initial halted)
set_option Elab.async false
variable {u v : Program} {x : Row} {k r : Nat} {d : Bool} {i : Int}

def saved (u : Program) (k : Nat) (d : Bool) := stateAt (u.take k) d
def source (u : Program) (d : Bool) := initial (program u) (pair d)
def after (u : Program) (d : Bool) := iterateSource CTS.next (source u d)

theorem savedStep (h : k<u.length) (d : Bool) :
    saved u (k+1) d=op u[k].1 u[k].2 (saved u k d) := by
  rw [saved,saved,List.take_succ_eq_append_getElem h,combine]
  rfl

theorem lastSaved (u : Program) (d : Bool) : saved u u.length d=stateAt u d := by
  rw [saved,List.take_length]

theorem nextAt (u : Program) (d : Bool) (k : Nat) :
    after u d (k+1)=CTS.next (after u d k) := by
  have e (s : CTS.Config (program u)) :
      iterateSource CTS.next s (k+1)=CTS.next (iterateSource CTS.next s k) := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih => exact ih (CTS.next s)
  exact e _

theorem reached (h : k≤u.length) (d : Bool) :
    after u d (2*k)=stage u k (saved u k d) := by
  induction k with
  | zero => rw [start];rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,nextAt,nextAt,ih (by omega),pairStep h,savedStep h]

theorem takeTune (f : Schedule) (u : Program) (k : Nat) :
    (tune f u).take k=tune f (u.take k) := by
  apply List.ext_getElem
  · simp only [tune,List.length_take,List.length_mapIdx]
  intro i h l
  simp only [tune,List.getElem_take,List.getElem_mapIdx]

theorem complement {y : Row} (h : Held (focus x i) y (state d)) :
    x (i+7)=d ∧ run x 1 (i+6)=(!d) := by
  have g (j : Nat) (l : j<8) : x (i+↑j)=(packet (state d)).testBit j := by
    have e := h.data j l
    rw [focus,Int.zero_add,Int.add_comm] at e
    exact e.symm
  constructor
  · rw [show (7:Int)=↑(7:Nat) by rfl,g _ (by decide)];cases d <;> rfl
  rw [run,run,Rule30.step,show i+6-1=i+↑(5:Nat) by omega,
    show i+6+1=i+↑(7:Nat) by omega,show i+6=i+↑(6:Nat) by omega,
    g 5 (by decide),g 6 (by decide),g 7 (by decide)]
  cases d <;> rfl

theorem registerPair (f : Schedule) (h : Ready x u d) (l : k≤u.length) :
    let A := history x u.length f u.length
    let a := center u.length k
    let b := saved (tune f u) k d
    A (65*k) (a+7)=b ∧ A (65*k+1) (a+6)=(!b) := by
  have z := prefixState (u:=u.take k) (v:=u.drop k) (x:=x) (d:=d) f (by simpa)
  rw [List.take_append_drop,List.length_take_of_le l] at z
  have g := complement z
  dsimp only
  rw [saved,takeTune,
    unchanged x _ f l _ (by unfold date;omega),
    unchanged x _ f l _ (by unfold date;omega),
    settled x u.length f k 1]
  exact g

theorem literal (f : Schedule) (h : Ready x u d) (l : k≤u.length) :
    let A := history x u.length f u.length
    let a := center u.length k
    let w := after (tune f u) d
    (w (2*k)).tape.head?=some (A (65*k) (a+7)) ∧
    (w (2*k+1)).tape.head?=some (A (65*k+1) (a+6)) := by
  have v : k≤(tune f u).length := by simpa [tune]
  obtain ⟨g,r⟩ := registerPair f h l
  dsimp only
  rw [nextAt,reached v,g,r]
  exact head ..

theorem ordinaryHeads (h : Ready x u d) (l : k≤u.length) :
    let a := center u.length k
    (after u d (2*k)).tape.head?=some (run x (65*k) (a+7)) ∧
    (after u d (2*k+1)).tape.head?=some (run x (65*k+1) (a+6)) := by
  have q := literal off h l
  rw [Bell.ordinary] at q
  simpa only [Bell.quiet] using q

end Rule30.Penta.Splice.Bell.Tag
