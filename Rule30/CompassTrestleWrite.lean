import Rule30.CompassTrestlePrime

/-!
One rear run continues after the empty indication. The natural index
labels its successive beats. Only every third beat starting with the
second is used. First waits for the next such beat on the physical film.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trestle

open ForwardBounce (Desk coast)
open ForwardLocal (probe Fast Steps ride Home now penalty)
open Pulse (Word)

inductive Beat (d : Nat) (a : Desk) (v : Bank) : Nat → Desk → Bank → Prop
  | first {b w} : Survey d a v b w → Beat d a v 0 b w
  | next {b c w z i k} : Beat d a v i b w → Step d b w c z k → Beat d a v (i+1) c z

def Rise (d : Nat) (a : Desk) (v : Bank) (b : Desk) (w : Bank) :=
  ∃ k, Beat d a v (3*k+2) b w

def First (d : Nat) (a : Desk) (v : Bank) (x b : Desk) (w : Bank) :=
  Rise d a v b w ∧ now d x<now d b ∧
    ∀ c z, Rise d a v c z → now d x<now d c → now d b≤now d c

def Write (d : Nat) (a : Desk) (v : Bank) (bit : Bool) (x : Desk) (t : Nat) :=
  ∃ b w c z k y u, First d a v x b w ∧ Steps 16 0 (now d b-now d x) y ∧
    Step d b w c z k ∧ ride d 16 (penalty bit) b c y u ∧
    Home 16 (now d c) u (now d (coast d x t))

inductive Emit (d : Nat) (a : Desk) (v : Bank) : Word → Desk → Desk → Prop
  | done {x} : Emit d a v [] x x
  | put {h w x t y} : Write d a v h x t →
      Emit d a v w (coast d x t) y → Emit d a v (h::w) x y

variable {O d i t : Nat} {a b x : Desk} {v w : Bank} {Ready : Desk → Prop}
  {bit : Bool} {r : Word}

theorem Armed.beat (s : Fast O d Ready) (g : Armed O d Ready a v)
    (f : Beat d a v i b w) : ForwardBounce.Beat (probe d) a i b ∧ Armed O d Ready b w := by
  induction f with
  | first f =>
    obtain ⟨u,h⟩ := g.survey s f
    exact ⟨.first u,h⟩
  | next _ k ih =>
    obtain ⟨u,h⟩ := ih
    obtain ⟨z,p⟩ := h.advance s k
    exact ⟨.next u z,p⟩

theorem Armed.loadBeat (s : Fast O d Ready) (g : Armed O d Ready a v)
    (f : ForwardBounce.Beat (probe d) a i b) :
    ∃ w, Beat d a v i b w ∧ Armed O d Ready b w := by
  induction f with
  | first f =>
    obtain ⟨_,u,h⟩ := g.loadSurvey s f
    exact ⟨_,.first u,h⟩
  | next _ k ih =>
    obtain ⟨_,u,h⟩ := ih
    obtain ⟨_,z,p⟩ := h.lift s k
    exact ⟨_,.next u z,p⟩

theorem Armed.rise (s : Fast O d Ready) (g : Armed O d Ready a v)
    (f : First d a v x b w) : ForwardLocal.First d a x b ∧ Armed O d Ready b w := by
  obtain ⟨⟨i,p⟩,q,h⟩ := f
  obtain ⟨k,y⟩ := g.beat s p
  refine ⟨⟨⟨i,k⟩,q,?_⟩,y⟩
  rintro c ⟨j,u⟩
  obtain ⟨_,z,_⟩ := g.loadBeat s u
  exact h c _ ⟨j,z⟩

theorem Armed.loadRise (s : Fast O d Ready) (g : Armed O d Ready a v)
    (f : ForwardLocal.First d a x b) : ∃ w, First d a v x b w ∧ Armed O d Ready b w := by
  obtain ⟨⟨i,p⟩,q,h⟩ := f
  obtain ⟨_,k,y⟩ := g.loadBeat s p
  refine ⟨_,⟨⟨i,k⟩,q,?_⟩,y⟩
  rintro c z ⟨j,u⟩
  exact h c ⟨j,(g.beat s u).1⟩

theorem Armed.write (s : Fast O d Ready) (g : Armed O d Ready a v) :
    Write d a v bit x t ↔ ForwardLocal.Write d a bit x t := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,f,k,h,m,u⟩
    obtain ⟨y,z⟩ := g.rise s f
    exact ⟨_,_,_,_,_,y,k,(z.advance s h).1,m,u⟩
  rintro ⟨_,_,_,_,_,f,k,h,m,u⟩
  obtain ⟨_,y,z⟩ := g.loadRise s f
  obtain ⟨_,l,_⟩ := z.lift s h
  exact ⟨_,_,_,_,_,_,_,y,k,l,m,u⟩

theorem Armed.emit (s : Fast O d Ready) (g : Armed O d Ready a v) :
    Emit d a v r x b ↔ ForwardLocal.Emit d a r x b := by
  constructor
  · intro f
    induction f with
    | done => exact .done
    | put k _ ih => exact .put ((g.write s).mp k) ih
  intro f
  induction f with
  | done => exact .done
  | put k _ ih => exact .put ((g.write s).mpr k) ih

end Rule30.Rotor.Front.Pair.Compass.Trestle
