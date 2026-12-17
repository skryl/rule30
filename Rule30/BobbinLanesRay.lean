import Rule30.BobbinLanesCell

/-!
Sharp witnesses for the spatial and temporal bounds. In these
pairs the first discrepant west site propagates exactly to the
operation pin. The six-site register is still identical at that
turn. The operation schedule was fixed during installation.
-/
namespace Rule30.ForwardLoom.Bobbin.Lanes
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

variable {x : Row} {p : Program} {n : Nat} {i : Value}

theorem prior (a : Station.Ready x p n i) (v : Viable i)
    {t : Nat} (h : detector.fires (run x t)) :
    ∃ j,period*j+64233+75806≤t ∧
      ∀ ⦃z q m⦄,Station.Ready z q m i → bit z j=bit x j → detector.fires (run z t) := by
  obtain ⟨k,e,u⟩ := (atTick a _).mp h
  rcases u with d|d|⟨_,j,l,f⟩
  · exact False.elim (v.2 d)
  · exact False.elim (v.1 d.1)
  refine ⟨j,by unfold anchor period at *;omega,?_⟩
  intro z q m b d
  rw [operation b,operation a] at d
  have w : q (m+j)=p (n+j) := by simpa using d
  exact (atTick b _).mpr ⟨_,e,.inr (.inr ⟨v,j,l,by rw [Hit,w];exact f⟩)⟩

def timed (r : Nat) := pack (deck (testAt r) 0) 0
def arrival (r : Nat) := period*(3*r)+64233

variable (r : Nat)

theorem prepared : Station.Ready (timed r) (testAt r) 0 0 := Station.initial _ _

theorem right : Rightmost (timed r) Tag.base (pole (3*r)) := by
  have u : Common (testAt r) repeatN 0 0 (3*r) := by
    intro j h
    simp [testAt,repeatN,show j≠3*r by omega]
  have v : testAt r (0+3*r)≠repeatN (0+3*r) := by simp [testAt,repeatN]
  obtain ⟨a,b⟩ := firstDifference (prepared r) Tag.baseReady u v
  refine ⟨a,?_⟩
  intro j l
  by_cases d : j<0
  · exact b j l d
  rw [timed,Tag.base,pack,pack,if_neg d,if_neg d]

theorem front : Rightmost (run (timed r) (arrival r)) (run Tag.base (arrival r)) 2446 := by
  have z := (right r).after (arrival r)
  rw [show pole (3*r)+↑(arrival r)=(2446:Int) by unfold pole extent arrival period;omega] at z
  exact z

theorem visible :
    six (timed r) (3*r)=Y++[false] ∧ six Tag.base (3*r)=Y++[false] ∧
    bit (timed r) (3*r)=false ∧ bit Tag.base (3*r)=true := by
  rw [actual (prepared r),actual Tag.baseReady,beforeTest r _ (by omega),
    (Station.cycle 0 r).1,operation (prepared r),operation Tag.baseReady,
    Nat.zero_add,testAt,decide_eq_true rfl,repeatN]
  decide +kernel

theorem exactDate (t : Nat) :
    detector.fires (run (timed r) t) ↔ ∃ z,t=arrival r+75806+period*z := by
  rw [(prepared r).spatial]
  simp only [testThreshold]
  constructor
  · rintro ⟨k,h,u⟩
    exact ⟨k-(3*r+2),by unfold anchor arrival period at *;omega⟩
  rintro ⟨z,h⟩
  exact ⟨3*r+2+z,by unfold anchor arrival period at *;omega,by omega⟩

theorem equality :
    ((arrival r+75806:Nat):Int)=78252-pole (3*r) ∧
    detector.fires (run (timed r) (arrival r+75806)) ∧
    (∀ t,t<arrival r+75806 → ¬detector.fires (run (timed r) t)) ∧
    ¬detector.eventually Tag.base := by
  refine ⟨by unfold arrival period pole extent;omega,(exactDate r _).mpr ⟨0,rfl⟩,?_,?_⟩
  · intro t h q
    obtain ⟨z,e⟩ := (exactDate r _).mp q
    omega
  rintro ⟨t,h⟩
  exact (Tag.baseReady.clock _).2.2 h

end Rule30.ForwardLoom.Bobbin.Lanes
