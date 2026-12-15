import Rule30.ForwardScoutTransfer

/-!
During the initial rear scan the walker's velocities depend on
the waiting pair's moves, independently of the scout.
-/
namespace Rule30.ForwardScout
open Rotor.Front.Pair.Compass
open Queue (budget)
open ForwardBounce (Desk coast)
open ForwardLocal (now ride Steps Home)
open ForwardTandem (Film)

inductive Sound (L : Film) (d : Nat) : Desk → Option Bool → Desk → Int → Int → Prop
  | one {a b x y} : probe L d a b 1 → ride d 43 112 a b x y → Sound L d a (some true) b x y
  | zero {a b c x z y} : probe L d a b 2 → ride d 43 112 a b x z →
      probe L d b c 1 → ride d 43 84 b c z y → Sound L d a (some false) c x y
  | empty {a b c x z y} : probe L d a b 2 → ride d 43 112 a b x z →
      probe L d b c 4 → ride d 43 84 b c z y → Sound L d a none c x y

inductive Load (L : Film) (d : Nat) : Desk → Desk → Int → Int → Prop
  | last {a b x y} : Sound L d a none b x y → Load L d a b x y
  | step {a b c v x y z} : Sound L d a (some v) b x z → Load L d b c z y → Load L d a c x y

def Prime (L : Film) (d : Nat) (a : Desk) (t : Nat) :=
  ∃ x b y, Steps (-128) 0 (budget d 1) x ∧ Load L d a b x y ∧
    Home 43 (now d b) y (now d (coast d a t))

variable {R : Desk → Prop} {d t : Nat} {L : Film} {a b : Desk} {v : Option Bool}
  {x y : Int}

theorem Fits.sound_back (f : Fits L d R) (h : R a) (g : Sound L d a v b x y) :
    ForwardLocal.Sound d a v b x y ∧ R b := by
  have t := f.back
  cases g with
  | one p r => exact ⟨.one (t.hop h p) r,t.stays h p⟩
  | zero p r q s =>
    have u := t.stays h p
    exact ⟨.zero (t.hop h p) r (t.hop u q) s,t.stays u q⟩
  | empty p r q s =>
    have u := t.stays h p
    exact ⟨.empty (t.hop h p) r (t.hop u q) s,t.stays u q⟩

theorem Fits.load_back (f : Fits L d R) (h : R a) (g : Load L d a b x y) :
    ForwardLocal.Load d a b x y := by
  induction g with
  | last p => exact .last (f.sound_back h p).1
  | step p _ ih =>
    obtain ⟨v,u⟩ := f.sound_back h p
    exact .step v (ih u)

theorem Fits.sound_out (f : Fits L d R) (h : R a) (g : ForwardLocal.Sound d a v b x y) :
    Sound L d a v b x y ∧ R b := by
  have t := f.out
  cases g with
  | one p r => exact ⟨.one (t.hop h p) r,t.stays h p⟩
  | zero p r q s =>
    have u := t.stays h p
    exact ⟨.zero (t.hop h p) r (t.hop u q) s,t.stays u q⟩
  | empty p r q s =>
    have u := t.stays h p
    exact ⟨.empty (t.hop h p) r (t.hop u q) s,t.stays u q⟩

theorem Fits.load_out (f : Fits L d R) (h : R a) (g : ForwardLocal.Load d a b x y) :
    Load L d a b x y := by
  induction g with
  | last p => exact .last (f.sound_out h p).1
  | step p _ ih =>
    obtain ⟨v,u⟩ := f.sound_out h p
    exact .step v (ih u)

theorem Fits.prime (f : Fits L d R) (h : R a) :
    Prime L d a t ↔ ForwardLocal.Prime d a t := by
  constructor <;> rintro ⟨x,b,y,u,v,w⟩
  · exact ⟨x,b,y,u,f.load_back h v,w⟩
  exact ⟨x,b,y,u,f.load_out h v,w⟩

end Rule30.ForwardScout
