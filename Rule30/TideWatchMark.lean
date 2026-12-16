import Rule30.TideWatchTrace

/-! The observer watches six consecutive readings of one stationary
cell. There is no sampling clock or start instruction. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

open Rule30.Penta.Match.Tide renaming Lane → TapeLane, Drives → Driven
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {x y : Row} {n t u k d : Nat} {b : Bool}
open Rule30.TideKernel.Watch (tone mode)

def mark (m : Nat → Bool) (t : Nat) :=
  5≤t ∧ m (t-5)=true ∧ m (t-4)=false ∧ m (t-3)=true ∧
    m (t-2)=false ∧ m (t-1)=false ∧ m t=true

def First (m : Nat → Bool) (t : Nat) :=
  mark m t ∧ ∀n,n<t → ¬mark m n

def heard (m : Nat → Bool) := ∃t,mark m t

theorem reference (t : Nat) : ¬mark tone t := by
  have q : ∀r : Fin 22,
      ¬ (tone r.val=true ∧ tone (r.val+1)=false ∧ tone (r.val+2)=true ∧
        tone (r.val+3)=false ∧ tone (r.val+4)=false ∧ tone (r.val+5)=true) := by decide +kernel
  rintro ⟨l,a,b,c,d,e,f⟩
  apply q ⟨(t-5)%22,by omega⟩
  have g (i : Nat) (w : i≤5) : tone ((t-5)%22+i)=tone (t-(5-i)) := by
    unfold tone;congr 1;omega
  exact ⟨(g 0 (by decide)).trans a,(g 1 (by decide)).trans b,
    (g 2 (by decide)).trans c,(g 3 (by decide)).trans d,
    (g 4 (by decide)).trans e,(g 5 (by decide)).trans f⟩

theorem silence {m : Nat → Bool} (g : ∀t,m t=tone t) : ¬heard m := by
  rw [funext g]
  exact fun ⟨t,h⟩ => reference t h

theorem contact {m : Nat → Bool} (l : 5≤t) (e : t%22=2)
    (g : ∀n,n<t → m n=tone n) (a : m t=true) : First m t := by
  constructor
  · have q (i j : Nat) (p : 1≤i) (d : i≤5) (r : j=(t-i)%22) :
        m (t-i)=tone j := by
      rw [g _ (by omega),r,tone,tone,Nat.mod_mod]
    refine ⟨l,?_,?_,?_,?_,?_,a⟩
    · exact (q 5 19 (by decide) (by decide) (by omega)).trans (by decide)
    · exact (q 4 20 (by decide) (by decide) (by omega)).trans (by decide)
    · exact (q 3 21 (by decide) (by decide) (by omega)).trans (by decide)
    · exact (q 2 0 (by decide) (by decide) (by omega)).trans (by decide)
    exact (q 1 1 (by decide) (by decide) (by omega)).trans (by decide)
  intro n d f
  apply reference n
  unfold mark at *
  rw [g _ (by omega : n-5<t),g _ (by omega : n-4<t),g _ (by omega : n-3<t),
    g _ (by omega : n-2<t),g _ (by omega : n-1<t),g _ d] at f
  exact f

/-- All earlier samples agree with the oscillator. -/
def good (z : Nat) (p : Plan) (t : Nat) :=
  ∀i : Fin t,(word z p i.val).testBit 0=tone i.val

def result (z : Nat) (p : Plan) (t : Nat) :=
  5≤t ∧ t%22=2 ∧ good z p t ∧ (word z p t).testBit 0=true

theorem detected (g : outside p) (e : result (seed b) p t) :
    First (sensor (row b) p) t := by
  refine contact e.1 e.2.1 ?_ ((output b p g _).trans e.2.2.2)
  intro n l
  exact (output b p g _).trans (e.2.2.1 ⟨n,l⟩)

theorem locked (g : outside p) (l : good (seed b) p d)
    (h : mode d (word (seed b) p d)=true)
    (far : ∀n i,d<n → p n=some i → 36≤i) :
    ∀t,sensor (row b) p t=tone t := by
  intro t
  by_cases w : t<d
  · exact (output b p g _).trans (l ⟨t,w⟩)
  exact stable _ _ g h far (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
