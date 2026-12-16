import Rule30.TrackFrontRegenerate
import Rule30.QueueVetoFuseTrackHistorySignal

namespace Rule30.TrackFront
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
set_option maxRecDepth 8192
set_option Elab.async false

/-! All times from startup and every station in the matching
residue class. Only the three most recent samples are needed. -/

open QueueVeto.FuseLine (First pulse live relay renew)
open QueueVeto.FuseTrack
open QueueVeto.FuseTrack.Phase (heard)

variable {x : Row} {q a b i : Int} {t T : Nat}

theorem absent (e : (q+i)%13=1)
    (g : ∀ u≤t,run x u i=bit (q+39*↑u+i)) : ¬pulse x i t := by
  let m := ((118-(q+i))%143).toNat/13
  have d (u : Nat) (l : u≤t) : run x u i=Phase.background m u := by
    rw [g u l,Phase.background]
    apply same
    unfold m
    omega
  rintro ⟨l,v,w,z⟩
  rw [d _ (by omega)] at v w z
  exact Phase.noPulse l v w z

theorem shift (l : 2≤t) :
    pulse x i (T+t) ↔ pulse (run x T) i t := by
  rw [pulse,pulse,show T+t-2=T+(t-2) by omega,show T+t-1=T+(t-1) by omega,
    run_add,run_add,run_add]
  simp only [l,show 2≤T+t by omega,true_and]

theorem before (h : Spot x q a) (e : (q+i)%13=1) (s : i+14≤a)
    (y : live (run x T) b) (d : i+5≤b) (u : t<T+2) : ¬pulse x i t := by
  have k : Base (run x T) b 66 := y.1
  have r : Base (run x (T+1)) (b-1) (66+39-1) := k.next (d:=true) (by simp)
  apply absent e
  intro j l
  rw [History.continuous h.1 r (show j≤T+1 by omega) i (by omega)]
  congr 1;omega

theorem arrival (h : Spot x q a) (e : (q+i)%13=1) (s : i+14≤a)
    (y : live (run x T) b) (d : i<b) (f : (q+39*↑T+b)%143=66) :
    ∃t : Nat,↑t=↑T+2*(b-i) ∧ First x i t ∧ live (run x t) i := by
  let n := (b-i).toNat/13
  have j : b-13*↑n=i := by unfold n;omega
  have a₁ := relay y (show 0<n by omega)
  have a₂ := renew y n
  rw [j] at a₁ a₂
  refine ⟨T+26*n,by omega,⟨(shift a₁.1.1).mpr a₁.1,?_⟩,by rw [run_add];exact a₂⟩
  intro u l
  by_cases v : u<T+2
  · exact before h e s y (by omega) v
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show T≤u by omega)
  rw [shift (by omega)]
  exact a₁.2 _ (by omega)

end Rule30.TrackFront
