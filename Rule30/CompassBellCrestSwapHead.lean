import Rule30.CompassBellCrestSwapSimulation

/-!
At the generated head the corresponding Turn input is available
as one literal site. Every value to its east can be arbitrary.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap
open HiddenTile
open Register (detector)

def site (h j : Nat) : Int := Turn.origin (space h) (length h-(j/18+1))
def spot (a : Input) (i : Nat) := site a.h (visit a i)
def atHead (a : Input) (i : Nat) := scene a (visit a i)
def tap (a : Input) (i : Nat) := atHead a i (spot a i)
def replace (a : Input) (i : Nat) := Register.set (atHead a i) (spot a i)

def used (a : Input) (i : Nat) := headOps a i++[Buffer.pass]
def rest (a : Input) (i : Nat) := (plan a).drop (slots a i+1)

variable {a b : Input} {i j : Nat}

theorem usedCount (a : Input) (i : Nat) : (used a i).length=slots a i+1 := by
  rw [used,List.length_append,headSize];rfl

theorem layout (l : i<a.h) : plan a=used a i++rest a i := by
  obtain ⟨v,e⟩ := expose l
  have g : plan a=used a i++v := by rw [used,List.append_assoc];exact e
  rw [rest,←usedCount,g,List.drop_left]

theorem splitAt (l : i<a.h) :
    plan a=headOps a i++Buffer.pass::rest a i := by
  have g := layout l
  rw [used,List.append_assoc] at g
  exact g

theorem room (l : i<a.h) : slots a i+1+(lift (rest a i)).length=length a.h := by
  rw [extent,←usedCount,←List.length_append,←layout l,spanAll];rfl

theorem location (l : i<a.h) :
    spot a i=Turn.origin (space a.h) (lift (rest a i)).length := by
  rw [spot,site,aligns l,show (18*slots a i+3)/18=slots a i by omega,
    show length a.h-(slots a i+1)=(lift (rest a i)).length by have := room l;omega]

theorem reached (l : i<a.h) :
    Turn.State (atHead a i) (space a.h) (carry a i) (lift (rest a i)) := by
  have p := installed a
  rw [layout l,join] at p
  have q := Turn.across _ p
  rw [extent,usedCount,act,used,Buffer.append,headValue,Buffer.applyAll,Buffer.applyAll,
    show Buffer.pass.next (carry a i)=carry a i by cases carry a i <;> rfl] at q
  rw [atHead,scene,arrived l]
  exact q

theorem value (l : i<a.h) : tap a i=carry a i := by
  rw [tap,location l]
  exact (reached l).1

theorem sampled (l : i<a.h) :
    (a.atStep (visit a i)).tape.head?=some (tap a i) := by
  rw [value l,reads (Nat.le_of_lt l)]

theorem onward (l : i<a.h) (x : Row) (e : Bool)
    (g : x (spot a i)=e) (p : ∀ z<spot a i, x z=atHead a i z) :
    Turn.State x (space a.h) e (lift (rest a i)) := by
  rw [location l] at g p
  exact ⟨g,fun z u => (p z u).trans ((reached l).2 z u)⟩

theorem changed (l : i<a.h) (e : Bool) :
    Turn.State (replace a i e) (space a.h) e (lift (rest a i)) := by
  rw [replace,location l]
  exact (reached l).change e

theorem verdict (l : i<a.h) {x : Row} {e : Bool}
    (p : Turn.State x (space a.h) e (lift (rest a i))) (t : Nat) :
    detector.fires (run x t) ↔ tick a (visit a i)+t=time a.h ∧ up a i<down a i+e.toNat := by
  have q := room l
  rw [p.correct (by unfold space Turn.margin;omega),act,remain l (splitAt l),
    time,Turn.read,arrived l]
  unfold space Turn.report Turn.duration
  omega

theorem control (l : i<a.h) (e : Bool) (t : Nat) :
    detector.fires (run (replace a i e) t) ↔
      tick a (visit a i)+t=time a.h ∧ up a i<down a i+e.toNat :=
  verdict l (changed l e) t

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap
