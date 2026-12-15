import Rule30.CompassBellApertureSevenSoundPortEscortFoot

/-!
After the first differing ray the single packet loses beats one
and three, whereas any train of at least two flags is back in
phase at beat two. The same installation supports both cases.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Flare.Focus (age aged location)
open Tide (address command crest pivot spot)
open ForwardLoom.Glass (Covers)
open Pulse (Word)
open Ruler (frame)

def events (c : Clock) (i n k : Nat) : Prop :=
  if k=2 then ∃v,c.E+n=Queue.launch (address i) (crest++false::v)
  else c.E+n=stamp i

structure Equipped (c : Clock) (i : Nat) : Prop where
  fixed : Calibrated c i
  play : ∀n k,0<k → k≤3 → events c i n k →
    run (c.row n) (duration c i+k) (pivot c i-57)=note (duration c i) k

variable {a b c : Clock} {i n e : Nat} {p : Int} {v : Word}

theorem Both.equipped (f : Both b i) (h : Covers a (age b e) p)
    (l : p≤endRay b i-3) : Equipped a i := by
  have t : endRay (age b e) i=endRay b i := location ..
  have s : pivot (age b e) i=pivot b i := location ..
  have y : p≤endRay (age b e) i := by omega
  have q := (placeAt h y).trans s
  have u := (endAt h y).trans t
  refine ⟨f.1.calibrated h (by omega),?_⟩
  intro n k g w z
  rw [q,show duration a i=duration b i by rw [duration,duration,q,u]]
  let j := endRay b i-↑k
  have z' : ∀r≥j,a.row n r=b.row (if k=2 then longer i else stamp i) r := by
    intro r m
    rw [h.row _ _ (by unfold j at m;omega),aged,←show a.E=e from h.E]
    unfold events at z
    by_cases d : k=2
    · rw [if_pos d] at z ⊢
      obtain ⟨v,A⟩ := z
      obtain ⟨o,B⟩ := split i v
      rw [A,B]
      apply b.periodic
      have t' : b.tap (address i+181)≤endRay b i-3 := by
        exact space b (j:=address i+179) (by omega)
      unfold j at m
      omega
    rw [if_neg d] at z ⊢
    rw [z]
  have w' := Ruler.same z' (duration b i+k) j (Int.le_refl _)
  have d := f.2 k g w
  rw [due,Ruler.add] at d
  rw [frame,show j+↑(duration b i+k:Nat)=pivot b i-57 by
    have := span b i;unfold j;omega] at w'
  exact w'.trans d

theorem Equipped.first (e : Equipped c i) (a : c.E+n=stamp i) :
    run (c.row n) (duration c i+1) (pivot c i-57)=(!drive (duration c i+1)) ∧
    run (c.row n) (duration c i+3) (pivot c i-57)=(!drive (duration c i+3)) := by
  constructor
  · exact e.play _ 1 (by decide) (by decide) (by rw [events,if_neg (by decide)];exact a)
  exact e.play _ 3 (by decide) (by decide) (by rw [events,if_neg (by decide)];exact a)

theorem Equipped.train (e : Equipped c i)
    (a : c.E+n=Queue.launch (address i) (crest++false::v)) :
    run (c.row n) (duration c i+2) (pivot c i-57)=drive (duration c i+2) :=
  e.play _ 2 (by decide) (by decide) (by rw [events,if_pos rfl];exact ⟨v,a⟩)

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
