import Rule30.MarchVaultSignal
import Rule30.MarchVaultShield

namespace Rule30.MovingReel.March.Vault
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open Drive (Command Good Program West boot rest)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 3000000

open Rotor.Front.Pair.Compass.Queue.Flare (Base bit same tick)
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First pulse)
open Packet (Has evolve)
open Plan.Packed (join)
open ForwardLoom.Braid (view_run)

variable {z : Row} {a i q d : Int} {t L : Nat}

/-! One column at the same phase for every program. The detector
takes every tick, including time zero and the entire loading phase. -/

def ear (L : Nat) : Int := -1001*↑L-17

def report (L : Nat) := 2002*L+47

def Route (z : Row) (L : Nat) (b : Bool) :=
  (∀j : Int, j< -845*(L:Int) → z j=bit (252+j)) ∧
  Base (run z (26*L)) (position L) 252 ∧
  word (run z (26*L)) (position L) 13=target b

variable {x y b : Bool} {n m : Nat} {f : Fin 16}

theorem route (n m : Nat) (f : Fin 16) (x y : Bool) :
    Route (source n m f x y) (count n m) (eval f x y) := by
  let u := tape n f (loadout m)
  have e : u.length=count n m := by
    unfold u;rw [length];simp [loadout,count];omega
  have h := launch n m f x y
  have g : Drive.West (station (source n m f x y) u.length)
      (Drive.skip (Drive.finite u) u.length) := by
    rw [e];exact h.1
  refine ⟨?_,?_,?_⟩
  · intro j l
    exact Drive.fixed g j (by rw [e];exact l)
  · simpa only [e] using Drive.exhausted g
  rw [←h.2]
  exact Center.words_equal (fun i _=>by simp [station,view])

theorem Route.startup (r : Route z L b) (l : t≤26*L+4) :
    run z t (ear L)=bit (252+39*↑t+ear L) :=
  untouched r.1 _ (by unfold ear;omega)

theorem Route.quiet (r : Route z L false) (t : Nat) : ¬pulse z (ear L) t := by
  apply TrackFront.absent (q:=252) (by unfold ear;omega)
  intro u _
  by_cases l : u≤26*L+4
  · exact r.startup l
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 26*L+4≤u by omega)
  rw [run_add,run_add,(shield r.2.1 r.2.2).background (by unfold ear position;omega)]
  exact same (by unfold ear position;omega)

theorem Route.ring (r : Route z L true) : First z (ear L) (report L) := by
  obtain ⟨h,u⟩ := signal r.2.1 r.2.2
  have d : ear L+15≤position L+5 := by unfold ear position;omega
  have e : (252-position L+ear L)%13=1 := by unfold ear position;omega
  obtain ⟨v,p,g,_⟩ := TrackFront.timed (T:=0) h (by omega) e
    (b:=position L+5) (by simpa [run] using h)
    (by simp only [run,Int.natCast_zero,Int.mul_zero,Int.add_zero,u];decide) d
  simp only [run,Int.natCast_zero,Int.mul_zero,Int.add_zero,u] at p
  have c : report L=26*L+v := by unfold report;unfold ear position at p;omega
  have l := g.1.1
  rw [c]
  refine ⟨(TrackFront.shift l).mpr g.1,?_⟩
  intro j k
  by_cases o : j<26*L+2
  · exact TrackFront.absent (q:=252) (by unfold ear;omega)
      (fun _ t=>r.startup (by omega))
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 26*L≤j by omega)
  exact fun h=>g.2 t (by omega) ((TrackFront.shift (by omega)).mp h)

end Rule30.MovingReel.March.Vault
