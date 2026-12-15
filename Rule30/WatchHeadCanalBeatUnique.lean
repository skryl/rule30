import Rule30.WatchHeadCanalBeatDecode

/-! The related source state is unique at every ordinary tick.
The stationary alarm only inspects sites zero and one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)
open Bell.Crest.Scan.Split.Grid.Series (Bank synchronized increasing separated)
open Compare.Series (second sites ready model)
open Compare (Clear)
open Bell.Crest.Scan.Split.Grid.Series (stageMember injective)
open Compare.Series (lastSlot)

variable {a b : Bank} {t u : Nat}

theorem later (p : Clear (layout a) t) (e : run (layout a) t=run (layout b) u)
    (l : u≤t) : a=b ∧ t=u := by
  have z := cancel (d:=t-u) (by rw [Nat.sub_add_cancel l];exact e :
    run (layout a) (t-u+u)=run (layout b) u)
  obtain ⟨k,h⟩ := fresh (fun _ h => p _ (by omega)) z
  rw [k,run] at z
  exact ⟨decode z h,by omega⟩

theorem identifies (p : Compare.Series.ready a t) (q : Compare.Series.ready b u)
    (e : scene a t=scene b u) : a=b ∧ t=u := by
  rcases Nat.le_total u t with l|l
  · exact later (prior p) e l
  obtain ⟨x,y⟩ := later (prior q) e.symm l
  exact ⟨x.symm,y.symm⟩

theorem functional {x : Row} {s r : CTS.Config model.prog}
    (h : sim.Rel s x) (g : sim.Rel r x) : s=r := by
  rcases h with ⟨a,i,p,rfl,rfl⟩
  rcases g with ⟨b,j,q,rfl,e⟩
  obtain ⟨rfl,rfl⟩ := identifies p q e
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
