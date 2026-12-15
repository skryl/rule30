import Rule30.ForwardScoutClear

/-!
The saved ray and phase are the same as in ForwardLocal after
every valid search. No run-length meter occurs in this search.
Locate's natural indices just record where the pair is.
-/
namespace Rule30.ForwardScout
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (data budget)
open CTS (Program)
open ForwardTandem (Film Aligned)
open ForwardBounce (Desk Search)
open ForwardLocal (Locate Live located)

def probe (L : Film) (d : Nat) : Search := fun a b r =>
  ∃ h x l n, Locate a.lag a.scene h x l ∧ Patrol L a.time d h l h n ∧
    b=⟨a.time+n,frame x (budget d n),h⟩ ∧ r=n%7

variable {L : Film} {d i j O : Nat} {a b c : Desk} {p : Program}

theorem unique (f : probe L d a b i) (g : probe L d a c j) : b=c ∧ i=j := by
  obtain ⟨_,_,_,_,p,f,rfl,rfl⟩ := f
  obtain ⟨_,_,_,_,q,g,rfl,rfl⟩ := g
  obtain ⟨rfl,rfl,rfl⟩ := p.unique q
  obtain rfl := f.unique g
  exact ⟨rfl,rfl⟩

theorem same (u : Live p L O a) :
    probe L (data p).length a b i ↔ ForwardLocal.probe (data p).length a b i := by
  obtain ⟨t,x,h⟩ := a
  obtain ⟨r,f,v,q⟩ := u
  dsimp only at f v q
  subst x
  obtain ⟨j,m,e⟩ := Ruler.decompose (O+t) f.positive
  have prev := ForwardLocal.search f v e
  have fresh : probe L (data p).length
      ⟨t,ForwardDelay.view (L t) h (ForwardPulse.rail (-2) h),h⟩
      ⟨t+2^j,frame (ForwardLocal.contact L ⟨t,r⟩) (budget (data p).length (2^j)),
        ForwardLocal.lag ⟨t,r⟩⟩ (2^j%7) :=
    ⟨_,_,_,_,located f v,patrol f e,rfl,rfl⟩
  constructor
  · intro y
    obtain ⟨rfl,rfl⟩ := unique y fresh
    exact prev
  intro y
  obtain ⟨rfl,rfl⟩ := ForwardLocal.probe_unique y prev
  exact fresh

/-- Local equivalence on valid starts and closure of the domain.
No hypothesis is needed for the output desk. -/
structure Fits (L : Film) (d : Nat) (R : Desk → Prop) : Prop where
  eq : ∀ {a b i}, R a → (probe L d a b i ↔ ForwardLocal.probe d a b i)
  step : ∀ {a b i}, R a → ForwardLocal.probe d a b i → R b

theorem fits (q : ∀ k, L k=(Queue.panel p).stream (O+k)) :
    Fits L (data p).length (Live p L O) := by
  refine ⟨fun u => same u,?_⟩
  intro a b i u f
  have saved := u
  obtain ⟨r,z,_⟩ := saved
  obtain ⟨j,m,e⟩ := Ruler.decompose (O+a.time) z.positive
  obtain ⟨_,k,w,_⟩ := (ForwardLocal.follows q).obtainNext u (j:=j) ⟨m,e⟩
  rw [(ForwardLocal.probe_unique f k).1]
  exact w

end Rule30.ForwardScout
