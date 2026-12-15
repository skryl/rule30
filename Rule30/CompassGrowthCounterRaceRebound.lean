import Rule30.CompassGrowthCounterRaceStrideReport
import Rule30.CompassGrowthCounterRaceCascadeCode

/-!
A single incoming Y wave times an unbounded number of passes.
A head meeting the wave eastward and returning to its original
position sees a new distance one third of the old one. The
residue correction is a bounded part of the controller.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
open Stop (detector)
open Queue.Flare (Wave)

def site (m : Nat) := Queue.Flare.site (11*(3*m)+1)
def Front (m t : Nat) (z : Row) := Wave z (site m) (18+t)
def limit (m : Nat) := 858*m+26
def next (m : Nat) := 858*(m-m/3)
def scan (i : Nat) := 286*i+7
def pin (i : Nat) : Int := 286*(i:Int)+11
def home (m i : Nat) := 858*(m-2*(m/3))+24+858*i

variable {m t k : Nat} {z : Row}

theorem openWave (m : Nat) : Front m 0 (upper (3*m)) := incoming _

theorem Front.after (a : Front m t z) (k : Nat) : Front m (t+k) (run z k) := by
  rw [Front,←Nat.add_assoc]
  exact a.run k

theorem Front.silent (a : Front m t z) (b : t<limit m) : ¬detector.fires z := by
  rw [Stop.fires]
  exact Queue.Flare.Wave.dark a (by unfold Queue.Flare.flightTime;unfold limit at b;omega)

theorem Front.alarm (a : Front m t z) (b : t≤limit m) :
    detector.fires (run z (limit m-t)) ∧
      ∀k<limit m-t, ¬detector.fires (run z k) := by
  have v := Queue.Flare.Wave.signal a (by unfold Queue.Flare.flightTime;unfold limit at b;omega)
  rw [show Queue.Flare.flightTime (11*(3*m)+1)-(18+t)=limit m-t by
    unfold Queue.Flare.flightTime limit;omega] at v
  exact ⟨(Stop.fires _).mpr v.1,fun k l g => v.2 k l ((Stop.fires _).mp g)⟩

theorem Front.shrink (a : Front m (next m+t) z) : Front (m/3) t z := by
  unfold Front Wave at *
  rw [show Queue.Flare.center (site m) (18+(next m+t))=
      Queue.Flare.center (site (m/3)) (18+t) by
        unfold Queue.Flare.center site Queue.Flare.site next;omega,
    show (18+(next m+t))%26=(18+t)%26 by unfold next;omega] at a
  apply a.phase
  rw [Queue.Flare.modulo (18+t),Queue.Flare.modulo (18+(next m+t)),
    show (18+(next m+t))%26=(18+t)%26 by unfold next;omega]

theorem Front.later (a : Front m t z) (b : t+k=next m) :
    Front (m/3) 0 (run z k) := by
  apply Front.shrink
  rw [Nat.add_zero,←b]
  exact a.after k

theorem frontSite (m t : Nat) :
    Queue.Flare.center (site m) (18+t)=13+429*(m:Int)-↑(t/2) := by
  unfold Queue.Flare.center site Queue.Flare.site
  omega

theorem Front.stock (a : Front m t z) (j : Int) (h : j<13+429*(m:Int)-↑(t/2)) :
    z j=Queue.Flare.bit (12+39*(t:Int)+j) := by
  rw [a.1 _ (by rw [frontSite];omega)]
  apply Queue.Flare.same
  unfold Queue.Flare.phase Queue.Flare.center site Queue.Flare.site
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
