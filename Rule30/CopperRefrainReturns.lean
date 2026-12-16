import Rule30.CopperRefrainBudget

/-! Each report fits inside a real command interval even after polarity correction. Taking a narrower interval at each scale preserves all forty disjoint witnesses. -/
namespace Rule30.Copper.Refrain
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

open Track.Mirror (tape)
open Forte (rig)
open Bellows (terminal copies listen)

variable {x y j : Nat}

theorem near (h : x≤y) (N : Nat) (l : Bellows.date x y≤N) :
    ∃t,4*N≤3*t ∧ t+13<2*N ∧ listen (Forte.row x y) t := by
  let q := rig x y
  have d : 590≤Chant.due q := by
    have r : 0<q.tick := Nat.lt_of_le_of_lt (Nat.zero_le _) (Forte.joint x y).2.post
    unfold Chant.due Chant.links
    omega
  change Chant.due q≤N at l
  have b := (Forte.joint x y).1.contact.trans (decide_eq_true h)
  obtain ⟨t,a,c,e⟩ := Bellows.repeatAt q (tape x y) b ((N+(N+2)/3+140-Chant.due q)/129)
  rw [Forte.board]
  exact ⟨t,by omega,by omega,e⟩

private theorem times {r i j : Nat} (h : i≤j) :
    2^i*r≤2^j*r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

theorem many (h : x≤y) {a b r n : Nat} (p : Bellows.date x y≤a)
    (q : 3*n≤4*a) (l : 2^r*a≤b) : copies (Forte.row x y) n b r := by
  have v (i : Fin r) :
      ∃t,4*(2^i.val*a)≤3*t ∧ t+13<2^(i.val+1)*a ∧ listen (Forte.row x y) t := by
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact near h _ (Nat.le_trans p (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))
  let f (i : Fin r) := Classical.choose (v i)
  have g (i : Fin r) :
      4*(2^i.val*a)≤3*f i ∧ f i+13<2^(i.val+1)*a ∧ listen (Forte.row x y) (f i) :=
    Classical.choose_spec (v i)
  refine ⟨f,?_,?_⟩
  · intro i
    have s := (g i).1
    have d : a≤2^i.val*a := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    exact ⟨by omega,Nat.lt_of_lt_of_le (g i).2.1 (Nat.le_trans (times i.isLt) l),(g i).2.2⟩
  intro i j r
  have b := Nat.lt_of_lt_of_le (g i).2.1 (times r)
  have w := (g j).1
  omega

theorem perCycle (e : terminal x y j) :
    copies (Forte.row x y) (launch x y j) (launch x y (j+40)) 40 := by
  have h : High (Scale.initial x y) (j+0) := (Bellows.highs e 0).mpr (.inl rfl)
  have l := Bellows.delivered e
  exact many (Bellows.positive e) (a:=Bellows.time x y j) (by omega)
    (stretch e (i:=0) (by decide) h) (Nat.le_trans (Bellows.period e) (base _ _ _))

theorem perHigh (e : terminal x y j) (i : Nat) (l : i<40) (h : sensor x y (j+i)=true) :
    copies (Forte.row x y) (launch x y (j+i)) (launch x y (j+i+1)) (Bellows.growth i) := by
  have z := (high x y _).mpr h
  have a : Bellows.date x y≤Bellows.time x y j := by have := Bellows.delivered e;omega
  exact many (Bellows.positive e) (Nat.le_trans a (Bellows.ordered (Nat.le_add_right _ _)))
    (stretch e l z) (Nat.le_trans (Bellows.long e i l z) (base _ _ _))

end Rule30.Copper.Refrain
