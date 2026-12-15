import Rule30.CompassBellCrestRibbonInput

/-!
A counterfactual comparison starting at any live phase-one row.
Set only site 17. With a one the adjacent detector is already high
and the lower alarm is first high 29 ticks later. With a zero these
first reports are excluded for 11 and 40 ticks respectively.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
open Pulse (Word)
open Queue.Flare
open Queue.Flare.Port (Rest Call Ready request)
open Center.Reverse (word)
open Relay (Before)

def setHead (x : Row) (b : Bool) : Row := fun j => if j=17 then b else x j

variable {x : Row} {w : Word} {k : Nat}

theorem valid (e : Before w (3*k+1)) : Ready (snapshot w (3*k+1)) 9 := by
  rcases input e with ⟨h,_⟩|⟨h,_⟩
  · exact h.ready
  refine ⟨h.1,?_⟩
  rw [←Queue.Flare.Port.shrink _ _ 9 8 (by decide),h.2]

theorem changed (h : Ready x 9) (b : Bool) : Ready (setHead x b) 9 := by
  constructor
  · intro j l
    rw [setHead,if_neg (by omega)]
    exact h.1 _ l
  have g : word (setHead x b) 9 8=word x 9 8 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases e : j<8
    · rw [Center.word_bit _ _ e,Center.word_bit _ _ e,setHead,if_neg (by omega)]
    have q := Nat.pow_le_pow_right (by decide : 0<2) (show 8≤j by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ 8) q),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ 8) q)]
  exact g.trans h.2

theorem high (h : Ready x 9) :
    trigger.fires (setHead x true) ∧ first (setHead x true) 29 := by
  have g : Ready (setHead x true) (site 0) := changed h true
  have d := Center.word_bit x 9 (show 7<8 by decide)
  rw [h.2] at d
  have q : request (setHead x true) (site 0) 0 := by
    exact ⟨d.symm,rfl⟩
  have p := Early.observed g (j:=0) ⟨q,fun _ l => by omega⟩
  exact ⟨p.1,(Early.timing g _).mp p⟩

theorem low (h : Ready x 9) :
    (∀ j<11, ¬trigger.fires (run (setHead x false) j)) ∧
    (∀ j<40, ¬lit (run (setHead x false) j)) := by
  have g : Ready (setHead x false) (site 0) := changed h false
  have q : ¬request (setHead x false) (site 0) 0 := fun p => Bool.false_ne_true p.2
  constructor
  · intro j l
    apply Early.quiet g
    intro i u
    rw [show i=0 by omega]
    exact q
  intro j l p
  obtain ⟨k,f⟩ := earliest (g.armed.detector.mp ⟨_,p⟩)
  have a := g.armed.report f
  obtain ⟨i,u,e⟩ := (Queue.Flare.Port.time g _).mp a
  have b : i≠0 := by rintro rfl;exact q u.1
  exact a.2 _ (by unfold flightTime at *;omega) p

theorem wire17 (e : Before w (3*k+1)) :
    let x := snapshot w (3*k+1)
    x 17=(Queue.Flare.Relay.atStep w (3*k+1)).tape.head?.getD false ∧
    trigger.fires (setHead x true) ∧ first (setHead x true) 29 ∧
    (∀ j<11, ¬trigger.fires (run (setHead x false) j)) ∧
    (∀ j<40, ¬lit (run (setHead x false) j)) :=
  ⟨(literalHead e).2,(high (valid e)).1,(high (valid e)).2,low (valid e)⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
