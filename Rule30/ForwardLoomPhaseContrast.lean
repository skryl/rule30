import Rule30.ForwardLoomPhaseErase

/-! The chosen diagnostic disables the detector and every
raw high-head parse at contact. The upper arithmetic observer
still reconstructs the unedited history. -/
namespace Rule30.SparseTag.Tuned
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Focus.Path (state)
open Duel (raw address)
open History (span)

def contact (m n : Nat) (b : Bool) : Visit := ⟨m,n,b,ticks (Duel.size m n)⟩
def altered (m : Nat) : Row := fun i => changed m m true (i+↑(ticks (Duel.size m m)))

variable (m n : Nat) (b : Bool)

theorem front :
    Rightmost (altered m) ((clock m m true).row (age (Duel.size m m)))
      ((clock m m true).tap (address (Duel.size m m)+1)) := by
  have h (i : Int) : (clock m m true).row (age (Duel.size m m)) i=
      opening m m true (i+↑(ticks (Duel.size m m))) := by
    rw [Clock.row,Ruler.frame,
      show (clock m m true).P*age (Duel.size m m)=ticks (Duel.size m m) from rfl,
      opening,active]
  constructor
  · rw [altered,h,position,changed,Copy.flip,if_pos rfl]
    simp
  intro i hi
  rw [altered,h,changed,Copy.flip,if_neg (by have := position m m true;omega)]

theorem noHigh (i : Nat) (v : Bits) :
    (clock m m true).parse (altered m) i (true::v)=false := by
  have a : (clock m m true).E+age (Duel.size m m)=
      Rotor.Front.Pair.Compass.Queue.launch (address (Duel.size m m)) (Duel.payload m m true) :=
    positive m
  rw [Duel.payload] at a
  exact Clock.erased a (front m) i v

theorem above : (contact m n b).Track (changed m n b) := by
  intro i hi
  dsimp only [contact,Visit.pin,Visit.size] at hi
  rw [changed,Copy.flip,if_neg (by omega)]
  rfl

theorem survives (u q : Nat) (l : span (Duel.size m n)≤q) :
    let v := {contact m n b with t:=ticks (Duel.size m n)+u}
    recover v.edge (History.sample (run (changed m n b) u) v.edge q)=some v :=
  ((above m n b).after u).history l

theorem passive {q : Nat} (l : span (Duel.size m m)≤q) :
    let i := Duel.index m m
    let v := contact m m true
    read v.edge (History.sample (changed m m true) v.edge q)=
      some (i,state program (raw m m true) i) := by
  have g : contact m m true=visit m m true (Duel.index m m) := by
    have e : ticks (Duel.size m m)=stamp m m true (Duel.index m m) := by
      rw [ticks,even,Duel.age]
      rfl
    rw [contact,visit,e]
  have h := above m m true
  rw [g] at h
  dsimp only
  rw [g]
  exact readLaunch h (Duel.valid m m true) l

theorem contrast :
    let v := contact m m true
    let i := Duel.index m m
    let s := state program (raw m m true) i
    let c := clock m m true
    let y := changed m m true
    Mark s ∧ c.parse (c.row (age v.size)) (3*i) s.tape=true ∧
    (∀ j w,c.parse (altered m) j (true::w)=false) ∧
    first (start m m true) (signal m m) ∧ ¬Rotor.Front.Pair.Compass.Queue.Flare.rings y ∧
    read v.edge (History.sample y v.edge (span v.size))=some (i,s) := by
  exact ⟨(endpoint m).2.1,(endpoint m).2.2.2.2.1,noHigh m,
    (intervention m).1,(intervention m).2.1,passive m (Nat.le_refl _)⟩

end Rule30.SparseTag.Tuned
