import Rule30.QueueVetoFuseTrackHistoryBound

/-! A stationary column can listen from startup. No independently
computed start date or previous silence hypothesis is required. -/
namespace Rule30.QueueVeto.FuseTrack.History
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option Elab.async false
open FuseLine (First pulse)
open Phase (listen heard)

def Watch (x : Row) := Base x 14 15

variable {x : Row} {s : Int} {t T m : Nat}

theorem prelude (w : Watch x) (g : Base (run x T) s 124) (l : 19≤s)
    (u : t<T+2) : ¬pulse x 0 t := by
  have k : Base (run x (T+1)) (s-1) (124+39-1) := g.next (d:=true) (by simp)
  have e (v : Nat) (r : v≤T+1) : run x v 0=Phase.background 9 v := by
    rw [column w k (by omega) (by omega) r,Phase.background]
    congr 1
  rintro ⟨a,b,c,d⟩
  rw [e _ (by omega)] at b c d
  exact Phase.noPulse a b c d

theorem delayed (l : 2≤t) :
    pulse x 0 (T+t) ↔ pulse (run x T) 0 t := by
  rw [pulse,pulse,show T+t-2=T+(t-2) by omega,show T+t-1=T+(t-1) by omega,
    run_add,run_add,run_add]
  simp only [l,show 2≤T+t by omega,true_and]

theorem fromStart (w : Watch x) (g : Base (run x T) s 124) (l : 19≤s) :
    heard x 0 ↔ heard (run x T) 0 := by
  constructor
  · rintro ⟨t,d⟩
    have f : T+2≤t := by
      apply Nat.le_of_not_gt
      intro u;exact prelude w g l u d
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show T≤t by omega)
    exact ⟨r,(delayed (by omega)).mp d⟩
  rintro ⟨t,d⟩
  exact ⟨T+t,(delayed d.1).mpr d⟩

theorem first (w : Watch x) (g : Phase.Face (run x T) s) (b : run x T s=true)
    (l : 0<m) (d : listen s m=0) :
    First x 0 (T+Phase.wait m) ∧ FuseLine.live (run x (T+Phase.wait m)) 0 := by
  have r := Phase.report g b l
  rw [d] at r
  refine ⟨⟨(delayed r.1.1.1).mpr r.1.1,?_⟩,by rw [run_add];exact r.2⟩
  intro t u
  by_cases y : t<T+2
  · exact prelude w g.1 (by unfold listen at d;omega) y
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show T≤t by omega)
  rw [delayed (by omega)]
  exact r.1.2 _ (by omega)

end Rule30.QueueVeto.FuseTrack.History
