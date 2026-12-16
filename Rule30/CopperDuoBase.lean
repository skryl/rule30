import Rule30.CopperDuoPlate

/-! A common preparation of the quiet branch. The two inputs are
installed separately. No computed function of the pair is needed. -/
namespace Rule30.Copper.Duo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Queue.Tower.Sentry.Canal
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Generated (Match stamp detector captured tested)
open Equal (pin roof west position topPosition strict)

variable (q : Setup) (a b : Bool)

def standby := Edge.rewind (plate q.k true true) (↑(delay q.k)) (Loop.span q)
def start : Row := fun i =>
  if i=pin q then a else if i=pin q-2 then !b else standby q i

theorem restored : run (standby q) (Loop.span q)=plate q.k true true :=
  (Edge.restored (stopped q.k true true) _).1

private theorem bounded {x : Row} {h : Int} (a : ∀ i>h,x i=false)
    (n : Nat) (i : Int) (l : h-↑n<i) : Edge.rewind x h n i=false :=
  (Edge.restored a n).2 0 (Nat.zero_le _) i (by omega)

theorem finite (i : Int) (l : roof q<i) : standby q i=false := by
  rw [topPosition] at l
  exact bounded (stopped q.k true true) _ _ l

theorem upper (i : Int) (l : pin q<i) :
    standby q i=liftRow (Loop.start q true) i := by
  have e : ∀ j≥i, frame (standby q) (Loop.span q) j=
      frame (liftRow (Loop.start q true)) (Loop.span q) j := by
    intro j h
    have u : 31<j+↑(Loop.span q) := by rw [position] at l;omega
    rw [frame,frame,restored,lifted,plate,if_neg (by omega)]
    exact (Loop.leading q true _ (by omega)).symm
  have z : Edge.Finite (liftRow (Loop.start q true)) := by
    exact ⟨roof q,fun j h => Loop.support q true _ (by unfold Equal.roof at h;omega)⟩
  exact Edge.previous ⟨_,finite q⟩ z e i (by omega)

theorem leftBase : Lower (standby q) (west q) 4 := by
  have h : Lower (run (standby q) (Loop.span q)) 0 4 := by
    rw [restored];exact (ready ..).1
  exact Copper.rewound h

theorem left : Lower (start q a b) (west q) 4 := by
  intro i
  have l := Equal.enough q
  rw [start,if_neg (by rw [position];unfold Equal.west;omega),
    if_neg (by rw [position];unfold Equal.west;omega),leftBase]

theorem support (i : Int) (l : roof q<i) : start q a b i=false := by
  have h := strict q
  rw [start,if_neg (by omega),if_neg (by omega),finite _ _ l]

theorem ahead (i : Int) (l : pin q<i) :
    start q a b i=liftRow (Loop.start q true) i := by
  rw [start,if_neg (by omega),if_neg (by omega),upper _ _ l]

theorem initial : start q a b (pin q)=a ∧ start q a b (pin q-2)=(!b) := by
  simp [start,show pin q-2≠pin q by omega]

theorem top : start q a b (roof q)=true := by
  rw [ahead q a b _ (strict q),liftRow,Equal.roof,Int.add_sub_cancel,Loop.top]

end Rule30.Copper.Duo
