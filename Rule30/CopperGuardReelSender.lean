import Rule30.CopperGuardReelSocket

/-! The complete autonomous orbit for an arbitrary calibrated ray.
A fixed periodic west and zero east suffice. The two generated bit
candidates are genuine first and second moving ranks throughout. -/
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
variable (s : Socket) (a b : Bool)

theorem bounded : ∀i>s.bound+s.upper,s.board a b i=false := by
  have := s.pos
  intro i l
  rw [board,Beam.east,s.top _ _ _ (by omega),Dart.lane,if_pos (by omega),s.stop _ (by omega)]

theorem installed : run (s.seed a b) s.time=s.board a b :=
  (Edge.restored (s.bounded a b) s.time).1

theorem finite : Edge.Finite (s.seed a b) :=
  ⟨s.bound+s.upper-↑s.time,fun _ l =>
    (Edge.restored (s.bounded a b) s.time).2 0 (Nat.zero_le _) _ (by omega)⟩

theorem fitted : Stop.Gate (run (s.seed a b) s.contact) s.station a b := by
  rw [contact,run_add,s.installed]
  exact s.located a b

theorem west : Base (s.seed a b) (Queue.Flare.site 0) 47 := by
  have h := (s.fitted a b).head
  rw [←run_add] at h
  exact (GuardReed.armed s.fits (rest h)).1

theorem pins : run (s.seed a b) s.time s.upper=a ∧
    run (s.seed a b) s.time (s.lower a)=(!b) := by
  have q := s.tips a b 0 (Nat.zero_le _)
  simp only [Int.natCast_zero,Int.sub_zero,Int.add_zero,run] at q
  rw [s.installed]
  exact ⟨q.1,q.2.1⟩

theorem shifted (t : Nat) (i : Int) :
    frame (s.board a b) t i=frame (s.patch a b) t (i-s.upper) := by
  rw [board,frame,Beam.translate,frame,show i+↑t-s.upper=i-s.upper+↑t by omega]

theorem rays :
    let x := s.board a b
    Rightmost (frame x s.c.period) x s.upper ∧
    Rightmost (frame x (s.c.period+s.c.period)) x (s.lower a) := by
  have h := Dart.bothRays s.c a (s.top a b)
  have m : s.lower a-s.upper=0-↑(Dart.distance s.c a) := by unfold lower g;omega
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [s.shifted,board,Beam.east,Int.sub_self]
    exact h.1.1
  · intro i l
    rw [s.shifted,board,Beam.east,h.1.2 _ (by omega)]
  · rw [s.shifted,board,Beam.east,m]
    exact h.2.1
  intro i l
  rw [s.shifted,board,Beam.east,h.2.2 _ (by omega)]

theorem samples :
    let x := s.seed a b
    let d := s.station-7
    let t := s.visit
    (Coupler.Wicket.Ready (run x (t+8)) d ∧ run x (t+8) (d+3)=b) ∧
    (b=true → Coupler.Wicket.Ready (run x (t+19)) d ∧ run x (t+19) (d+3)=a) ∧
    (b=true → a=true → Coupler.Wicket.Ready (run x (t+30)) d ∧ run x (t+30) (d+3)=false) := by
  have y := (s.fitted a b).samples
  simp only [←run_add,←Nat.add_assoc] at y
  dsimp only
  rw [show s.station-7+3=s.station-4 by omega]
  exact y

theorem signal (t : Nat) :
    Column.Heartbeat.breaks (s.seed a b) t ↔ t=Stop.arrival s.date a b :=
  (s.fitted a b).unique s.fits

theorem residue : s.date%3=1 := by
  unfold date due station
  omega

theorem active :
    (∃t,Column.Heartbeat.breaks (s.seed a b) t ∧ t%3≠2) ↔ (a && b)=false := by
  simp only [s.signal,exists_eq_left]
  exact Stop.phase s.residue

end Socket

end Rule30.Copper.GuardReel
