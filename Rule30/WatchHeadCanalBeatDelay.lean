import Rule30.WatchHeadCanalBeatEnd

/-!
A later row cannot masquerade as a new installation of greater
height. With no earlier alarm, look for a high bit at site 0
at the next full clock cycle after the deadline.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)
open Bell.Crest.Scan.Split.Grid.Series (Bank synchronized increasing separated)
open Compare.Series (second sites ready model)
open Compare (Clear)
open Bell.Crest.Scan.Split.Grid.Series (stageMember injective)
open Compare.Series (lastSlot)

variable {a b : Bank} {n t d : Nat} {x : Row}

theorem closedAt (p : Origin x n) (e : Clear x n) : Origin (run x n) 0 := by
  have g := past p e (Nat.le_refl _)
  rwa [Nat.sub_self] at g

theorem periodicHigh (p : Origin x n) (e : Clear x n)
    (l : n+31≤t) (r : (t-n-31)%12=0) : run x t 0=true := by
  have q := ((enter (closedAt p e)).2.after (t-n-27)).high
  rw [←run_add,←run_add,show n+(27+(t-n-27))=t by omega] at q
  rw [q,cell,if_neg (by omega),clock,show (t-n-27-4)%12=0 by omega]
  decide +kernel

theorem vacant (p : Origin x n) (z : Gap.Blank x t) (l : t<n) :
    Clear x t ∧ run x t 0=false := by
  obtain ⟨e,g,_⟩ := travels (d:=t) p z (by omega) (by omega)
  rw [show n-t=n-(t+1)+1 by omega] at g
  exact ⟨e,g.low⟩


theorem quietBand (l : a.h<b.h) (k : t≤deadline a+42) :
    Clear (layout b) t ∧ scene b t 0=false := by
  have smaller (i : Nat) : Compare.Series.first a<location b.h i :=
    Nat.lt_of_le_of_lt (increasing a.h a.bound)
      (Nat.lt_of_lt_of_le (separated l) (increasing b.h (Nat.zero_le i)))
  apply vacant (loaded _ _)
  · apply blank.mpr
    intro j e
    have v := (least b).2 j e
    have w : Compare.Series.first a<second b := smaller _
    unfold ask at v
    unfold deadline cutoff at k
    split at v <;> split at k <;> omega
  have w : Compare.Series.first a<Compare.Series.first b := smaller _
  unfold deadline cutoff at *
  split at k <;> split <;> omega

theorem fresh (p : Clear (layout a) d) (e : run (layout a) d=layout b) :
    d=0 ∧ a.h=b.h := by
  rcases age e with g|g
  · exact g
  let i := deadline a+31+(12-d%12)%12
  obtain ⟨w,v⟩ := quietBand (t:=i) g (by unfold i;omega)
  have z : Clear (layout a) (deadline a) := by
    intro t l
    by_cases u : t<d
    · exact p t u
    rw [←e] at w
    have r := w (t-d) (by unfold i;omega)
    rwa [←run_add,show d+(t-d)=t by omega] at r
  rw [scene,←e,←run_add,periodicHigh (x:=layout a) (loaded _ _) z
    (by unfold i;omega) (by unfold i;omega)] at v
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
