import Rule30.CopperGuardReelTurn

/-! The counterfactual movie agrees in column 2 with a genuine
orbit, including its entire pre-turn history. This comparison orbit
is used only for the diagnostic. It need not carry the original parse. -/
namespace Rule30.Copper.GuardReel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000
open GuardReed
open Packet (Has evolve)
open Plan.Packed (join)
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Ruler (frame)

namespace Socket
variable (s : Socket) (a b u v : Bool)

def movie (i : Nat) : Row :=
  if i<s.instant a then run (s.seed a b) i else run (s.edit a b u v) (i-s.instant a)

theorem sameMovie (i : Nat) : s.movie a b a b i=run (s.seed a b) i := by
  rw [movie]
  split
  · rfl
  rw [s.ordinary,row,←run_add,Nat.add_sub_of_le (by omega)]

theorem inverse : ∃y : Row,run y (s.instant a)=s.edit a b u v := by
  obtain ⟨m,h⟩ := ((s.finite a b).run (s.instant a))
  have z : ∀i>max m (s.right a),s.edit a b u v i=false := by
    have p := s.whereAt a
    intro i l
    rw [edit,Dart.put,if_neg (by omega),Dart.put,if_neg (by omega),row,h _ (by omega)]
  exact ⟨_,(Edge.restored z (s.instant a)).1⟩

theorem diagnostic :
    ∃y : Row,(∀i,run y i 2=s.movie a b u v i 2) ∧
      ∀i,Listener.hit y i ↔ i+1=Stop.arrival s.date u v ∧ (u && v)=false := by
  obtain ⟨y,e⟩ := s.inverse a b u v
  have f : Stop.Gate (run y s.contact) s.station u v := by
    rw [←s.times a,run_add,e]
    exact s.trial a b u v
  have h := f.head
  have z := (s.fitted a b).head
  rw [←run_add] at h z
  refine ⟨y,?_,?_⟩
  · intro i
    rw [movie]
    split
    next l =>
      have g := s.times a
      have k : i≤s.visit := by unfold visit;omega
      rw [GuardReed.west s.fits (rest h) k _ (by decide),
        GuardReed.west s.fits (rest z) k _ (by decide)]
    rw [←e,←run_add,Nat.add_sub_of_le (by omega)]
  have r := f.report s.fits
  have t : 11≤Stop.arrival s.date u v := r.1.1
  have p : Column.initialPair y (Stop.arrival s.date u v-1) := by
    rw [←Column.Heartbeat.pair_time (GuardReed.armed s.fits (rest h)),
      Nat.sub_add_cancel (by omega)]
    exact r
  intro i
  rw [Listener.pulse p,Nat.sub_add_cancel (by omega),Stop.phase s.residue]
  exact and_congr (by omega) Iff.rfl

end Socket

end Rule30.Copper.GuardReel
