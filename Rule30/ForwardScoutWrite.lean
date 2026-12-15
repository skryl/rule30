import Rule30.ForwardScoutPrime

/-!
Each bit appended uses the next rise and the following fall.
There is no extra delay when a failed scout is discarded.
-/
namespace Rule30.ForwardScout
open ForwardLocal (now ride Steps Home penalty)
open ForwardBounce (Desk Beat coast)
open ForwardTandem (Film)
open Rotor.Front.Pair.Compass.Pulse (Word)

def Rise (L : Film) (d : Nat) (a b : Desk) := ∃ k, Beat (probe L d) a (3*k+2) b

def First (L : Film) (d : Nat) (a x b : Desk) := Rise L d a b ∧ now d x<now d b ∧
  ∀ c, Rise L d a c → now d x<now d c → now d b≤now d c

def Write (L : Film) (d : Nat) (a : Desk) (v : Bool) (x : Desk) (t : Nat) :=
  ∃ b c k y z, First L d a x b ∧ Steps 16 0 (now d b-now d x) y ∧
    probe L d b c k ∧ ride d 16 (penalty v) b c y z ∧
    Home 16 (now d c) z (now d (coast d x t))

inductive Emit (L : Film) (d : Nat) (a : Desk) : Word → Desk → Desk → Prop
  | done {x} : Emit L d a [] x x
  | put {h w x t y} : Write L d a h x t →
      Emit L d a w (coast d x t) y → Emit L d a (h::w) x y

variable {R : Desk → Prop} {d t : Nat} {L : Film} {a b x : Desk}
  {v : Bool} {w : Word}

theorem Fits.rise (f : Fits L d R) (h : R a) :
    Rise L d a b ↔ ForwardLocal.Rise d a b := by
  unfold Rise ForwardLocal.Rise
  exact exists_congr fun _ => f.beat h

theorem Fits.first (f : Fits L d R) (h : R a) :
    First L d a x b ↔ ForwardLocal.First d a x b := by
  simp only [First,ForwardLocal.First,f.rise h]

theorem Fits.write (f : Fits L d R) (h : R a) :
    Write L d a v x t ↔ ForwardLocal.Write d a v x t := by
  constructor <;> rintro ⟨u,y,k,m,n,p,q,r,s,t'⟩
  · have l : R u := by
      obtain ⟨_,z⟩ := p.1
      exact (f.back.beat h z).2
    exact ⟨u,y,k,m,n,(f.first h).mp p,q,(f.eq l).mp r,s,t'⟩
  have l : R u := by
    obtain ⟨_,z⟩ := p.1
    exact (f.out.beat h z).2
  exact ⟨u,y,k,m,n,(f.first h).mpr p,q,(f.eq l).mpr r,s,t'⟩

theorem Fits.emit (f : Fits L d R) (h : R a) :
    Emit L d a w x b ↔ ForwardLocal.Emit d a w x b := by
  constructor
  · intro g
    induction g with
    | done => exact .done
    | put p _ ih => exact .put ((f.write h).mp p) ih
  intro g
  induction g with
  | done => exact .done
  | put p _ ih => exact .put ((f.write h).mpr p) ih

end Rule30.ForwardScout
