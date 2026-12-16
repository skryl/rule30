import Rule30.QueueVetoFuseTrackHistoryPath

/-! An intact Flare half at both ends of an arbitrary time
interval forces a smaller uninterrupted half throughout the interval.
The margins are independent of the time interval and eastern data. -/
namespace Rule30.QueueVeto.FuseTrack.History
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option Elab.async false

variable {x : Row} {a b p q : Int} {t T : Nat}

theorem between (h : Field x q a) (g : Field (run x T) (q+39*↑T) b)
    (l : t≤T) : Field (run x t) (q+39*↑t) (min (a-13) (b-3)) := by
  intro i r
  rcases locate h (i+↑t+1-a).toNat with f|⟨c,u,k⟩
  · rw [f.base.below _ _ (by omega)];congr 1;omega
  obtain ⟨d,v,w⟩ := k.walk t
  have z : i<d := by
    by_cases y : mark (run x t) (q+39*↑t) d<14
    · have := (w.1 y).2
      have nh : 0≤mark x q c := by unfold mark;omega
      omega
    obtain ⟨j,e,f⟩ := v.walk (T-t)
    have u := (f.2 (by omega)).2
    have m : mark (run (run x t) (T-t)) (q+39*↑t+39*↑(T-t:Nat)) j≤17 := by
      have s := (Edge.test e).1
      unfold mark;omega
    have d : b≤j := by
      apply Int.le_of_not_gt
      intro s
      apply e.2
      rw [←run_add,Nat.add_sub_of_le l,g _ s]
      congr 1;omega
    omega
  exact field v.1 _ z

theorem continuous (h : Base x a p) (g : Base (run x T) b q) (l : t≤T) :
    Field (run x t) (p-a+39*↑t) (min (a-13) (b-3)) := by
  have e := Phase.agree h (Back.past g)
  apply between (a:=a) (T:=T) _ _ l
  · intro i v
    rw [h i v];congr 1;omega
  intro i v
  rw [g i v]
  exact same (by omega)

theorem column (h : Base x a p) (g : Base (run x T) b q)
    (f : 14≤a) (k : 4≤b) (l : t≤T) : run x t 0=bit (p-a+39*↑t) := by
  have u := continuous h g l 0 (by omega)
  rwa [Int.add_zero] at u

end Rule30.QueueVeto.FuseTrack.History
