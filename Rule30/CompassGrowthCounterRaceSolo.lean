import Rule30.CompassGrowthCounterRaceChasePark

/-!
At the first INC X an external point walker leaves site 5.
It moves west one site in ten ticks and samples one cell at
each new site. The expected background uses only a 143-phase
clock. Its first discrepancy is at distance y−12.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
open Queue.Flare (bit)
variable {p s m y d : Nat} {r : Option (Fin 13)} {z : Row}

def sampleTime (p m d : Nat) := visit p m+132+10*d
def site (d : Nat) : Int := 5-↑d
def dial (d : Nat) : Fin 143 := ⟨d%143,by omega⟩
def expected (i : Fin 143) := bit (108+389*↑i.val)
def changed (i : Fin 143) (b : Bool) := b ^^ expected i

theorem exposed (a : Pass p s m y r z) (b : 12+d≤y) :
    run z (sampleTime p m d) (site d)=run (source p (m+y)) (sampleTime p m d) (site d) := by
  have l := a.stage.roomFor (i:=m) (Nat.le_refl _)
  have f : s≤sampleTime p m d := by unfold sampleTime;omega
  have u : sampleTime p m d≤visit p (m+y) := by unfold sampleTime visit;omega
  have g := a.stage.ready
  have w := (g.mount (by omega)).above (k:=sampleTime p m d-s) (j:=site d)
    (by unfold site gap finish;unfold sampleTime visit at *;omega)
  have e := g.ideal.low (k:=sampleTime p m d-s) (by omega) (site d) (by unfold site;omega)
  rw [←run_add,Nat.add_sub_of_le f] at w
  rw [Nat.add_sub_of_le f] at e
  rw [w,e,Feedback.boundary _ _ (by unfold Feedback.edge ray site sampleTime visit;omega)]

theorem background (p m d : Nat) :
    run ether (sampleTime p m d) (site d)=expected (dial d) := by
  rw [periodic,expected]
  apply Queue.Flare.same
  dsimp [dial,sampleTime,site,visit,base];omega

theorem seen (a : Pass p s m y r z) (b : 12+d≤y) :
    changed (dial d) (run z (sampleTime p m d) (site d))=decide (12+d=y) := by
  rw [changed,exposed a b,←background p m d]
  by_cases e : 12+d=y
  · have h : site d=ray p (m+y)+↑(sampleTime p m d) := by
      unfold site ray sampleTime visit;omega
    rw [h,outer,periodic,decide_eq_true e,show index p (m+y) (sampleTime p m d)+1=
      12+39*↑(sampleTime p m d)+(ray p (m+y)+↑(sampleTime p m d)) by unfold index;omega]
    simp
  rw [higher _ _ _ (by unfold ray sampleTime site visit;omega),decide_eq_false e]
  simp

theorem projected (a : Pass p s m y r z) (b : 12+d≤y) :
    let w := run z (sampleTime p m d)
    run w d 5=changed (dial d) (w (site d)) := by
  have h := (Chase.pins a b).1
  dsimp only
  rw [←run_add,seen a b,show sampleTime p m d+d=visit p (m+(12+d)) by
    unfold sampleTime visit;omega]
  exact h

theorem relay (a : Pass p s m y r z) (b : 12+d≤y) (v : Bool) :
    let w := run z (sampleTime p m d)
    run (Growth.replace w (site d) v) d 5=changed (dial d) v := by
  let w := run z (sampleTime p m d)
  by_cases e : w (site d)=v
  · have g : Growth.replace w (site d) v=w := by
      funext j
      by_cases h : j=site d
      · subst j;rw [Growth.replace,if_pos rfl,e]
      rw [Growth.replace,if_neg h]
    change run (Growth.replace w (site d) v) d 5=_
    rw [g,←e];exact projected a b
  have g : Rightmost w (Growth.replace w (site d) v) (site d) :=
    ⟨by rw [Growth.replace,if_pos rfl];exact e,
      fun _ _ => by rw [Growth.replace,if_neg (by omega)]⟩
  have l := (g.after d).1
  rw [show site d+↑d=5 by unfold site;omega] at l
  have h : run w d 5=changed (dial d) (w (site d)) := projected a b
  rw [h,changed] at l
  exact (by decide : ∀ u v b x : Bool,u≠v → (u ^^ b)≠x → x=(v ^^ b)) _ _ _ _ e l

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
