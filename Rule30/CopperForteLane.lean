import Rule30.CopperFortePair

/-! The two orders and the tied case each supply exactly two variable highs over the shadow fields. At the next digit both branches return to a phase-four high. -/
namespace Rule30.Copper.Forte
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Verse (A held packet picked atY stem word)
theorem other (v : Bool) :
    ∃t, Track.Latch.view alphabet .odd (packet (picked v))=
      Track.frame [true] (A.place (.shadow (held v))) (16*A.B)++t := by
  have d : Track.ok controller .odd (.cell false (picked v))=true := by cases v <;> rfl
  have e : ∃t, Track.expand controller (A.extra controller) .odd (.cell false (picked v))=
      .shadow (held v)::t := by cases v <;> exact ⟨_,rfl⟩
  obtain ⟨t,h⟩ := e
  rw [packet,Track.Mirror.block,Track.Latch.block_same alphabet controller d]
  change ∃t, Track.pick (Lane.odd.stride A.B) (Lane.odd.offset A.B) (A.block controller (A.program controller) _)=_
  rw [Track.Alphabet.filled A controller d rfl,h,Track.Alphabet.tape_cons]
  exact ⟨_,rfl⟩


def number (a : Nat) := Verse.index a+1
def census (a : Nat) (l : Lane) := population (view l (stem a))+1
def cursor (a : Nat) := 2*number a
def total (a : Nat) := census a .odd+census a .even

theorem address (v : Bool) : A.place (.shadow (held v))<atY+1 :=
  by cases v <;> decide

theorem enough : atY+1≤16*A.B := by
  have p := A.inside (.shadow (held true))
  unfold atY;omega

theorem frameSize (a : Nat) (l : Lane) (d : l=.odd ∨ l=.even) :
    (view l (stem a)).length+ (atY+1)=number a := by
  unfold number Verse.index view Track.Latch.view
  rw [Nat.add_assoc]
  rcases d with rfl|rfl
  · let C := (Track.Latch.enlarge alphabet).B
    have z := A.base
    have g : 2≤C := z
    have q : Lane.odd.stride C∣(stem a).length := Verse.alignStem a
    have r : Lane.even.stride C∣(stem a).length := Verse.alignStem a
    rw [Track.pick_length_of_dvd (Lane.odd.positive g) (Lane.odd.bound g) _ rfl q,
      Track.pick_length_of_dvd (Lane.even.positive g) (Lane.even.bound g) _ rfl r]
    rfl
  rfl

theorem both {a b : Nat} {v : Bool} (h : Scale.Valid a b v) (l : Lane) (d : l=.odd ∨ l=.even) :
    (view l (word a b v))[number a]?=some false ∧
    population ((view l (word a b v)).take (number a))=census a l := by
  have g : ∃t,word a b v=stem a++(packet (picked v)++t) := by
    rcases h with p|⟨rfl,rfl⟩
    · exact Verse.decomposition p v
    exact Scale.equalSplit a
  obtain ⟨t,w⟩ := g
  have s : ∃u,view l (packet (picked v))=
      Track.frame [true] (A.place (.shadow (held v))) (16*A.B)++u := by
    rcases d with rfl|rfl
    · exact other v
    exact Verse.shadow v
  obtain ⟨u,e⟩ := s
  have l1 : l.stride (Track.Latch.enlarge alphabet).B ∣ (stem a).length :=
    by rcases d with rfl|rfl <;> exact Verse.alignStem a
  have l2 : l.stride (Track.Latch.enlarge alphabet).B ∣ (packet (picked v)).length :=
    by rcases d with rfl|rfl <;> exact Verse.align v false
  have f := window (view l (stem a)) (u++view l t) _ _ _ (address v) enough
  rw [frameSize a l d] at f
  unfold view at *
  rw [w,Track.Latch.view_append alphabet _ _ l1,Track.Latch.view_append alphabet _ _ l2,e,
    List.append_assoc (Track.frame _ _ _)]
  exact f

theorem digits {a b : Nat} {v : Bool} (h : Scale.Valid a b v) :
    (half (word a b v))[cursor a]?=some false ∧
      population ((half (word a b v)).take (cursor a))=total a := by
  have o := both h .odd (Or.inl rfl)
  have e := both h .even (Or.inr rfl)
  rw [cursor,lower,paired _ _ _ (lower _) (upper _),o.1,o.2,e.2]
  exact ⟨rfl,rfl⟩

end Rule30.Copper.Forte
