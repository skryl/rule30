import Rule30.CompassBellApertureSevenSoundPortEscortDeck

/-!
The 56 guard bits and a single vertical trace at the receiver
suffice for the whole tape precision, including its empty delimiter.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock precision)
open Tide (address command crest pivot)
open ForwardLoom.Glass (Covers)
open Ruler (frame)

def endRay (c : Clock) (i : Nat) := c.tap (address i+179)
def duration (c : Clock) (i : Nat) := (pivot c i-57-endRay c i).toNat

theorem length (i : Nat) : precision (address i) crest=address i+180 := by
  rw [precision,show crest.length=59 from rfl]

theorem spaceFor (c : Clock) (i : Nat) : endRay c i≤pivot c i-267 := by
  have g := pitch c (j:=address i+1) (by omega) 89
  rw [show address i+1+2*89=address i+179 by omega] at g
  exact g

theorem span (c : Clock) (i : Nat) :
    210≤duration c i ∧ pivot c i-57-↑(duration c i)=endRay c i := by
  have := spaceFor c i
  unfold duration
  omega

theorem gap (c : Clock) {i j : Nat} (l : i+2≤j) : pivot c j+1≤endRay c i-3 := by
  have h := c.decreasing (j:=address i+179+3) (k:=address j+1)
    (by unfold address command;omega)
  have := Tide.level c (address i+179) 3
  unfold pivot endRay
  omega

theorem placed {x y : Row} {q : Int} {D : Nat} (h : Signal x q D) (s : Strip x q)
    (l : 130≤D) (a : ∀z≥q-57-↑D,y z=x z) : Signal y q D ∧ Strip y q := by
  have f : Strip y q := by
    refine ⟨?_,?_⟩
    · intro i b
      rw [a _ (by omega)]
      exact s.guard i b
    intro i b
    rw [a _ (by omega)]
    exact s.lower i b
  refine ⟨⟨f.detect.mpr ((a _ (by omega)).trans h.read),?_⟩,f⟩
  intro t b
  have e := Ruler.same a t (q-57-↑t) (by omega)
  rw [frame,frame,Int.sub_add_cancel] at e
  exact e.trans (h.2 t b)

def Installed (c : Clock) (i : Nat) :=
  Signal (c.row (stamp i)) (pivot c i) (duration c i) ∧
    Strip (c.row (stamp i)) (pivot c i)

variable {a b : Clock} {i : Nat} {p : Int}

theorem endAt (h : Covers a b p) (l : p≤endRay b i) : endRay a i=endRay b i :=
  h.tap l

theorem placeAt (h : Covers a b p) (l : p≤endRay b i) : pivot a i=pivot b i :=
  Tide.point h (by have := spaceFor b i;omega)

theorem sameDuration (h : Covers a b p) (l : p≤endRay b i) :
    duration a i=duration b i := by
  rw [duration,duration,placeAt h l,endAt h l]

theorem save (h : Covers a b p) (l : p≤endRay b i) (f : Installed b i) :
    Installed a i := by
  unfold Installed
  rw [placeAt h l,sameDuration h l]
  have := span b i
  exact placed f.1 f.2 (by omega) (fun _ u=>h.row _ _ (by omega))

theorem Deck.installed {r : Nat} (a : Deck r) (i : Nat) : Installed (a.push i).c i :=
  let h := (a.adjusted i).full
  ⟨h.signal _,h.initial⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
