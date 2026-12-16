import Rule30.CopperGuardReelStopReport
import Rule30.CopperDartRead
/-! Equalize all initial spacings. First close the positive gap to
one or two cells. From that turn the leading OR and the conditional
last bit coast west. The final gate has a single date, coordinate
and western stock, independent of both symbols and their gap. -/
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

open Quick.Seven.Library.Steer.Back (repair restore)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

structure Socket where
  c : Dart.Ray
  bound : Int
  stop : ∀i>bound,c.x i=false
  pos : 0≤bound
  time : Nat
  slack : Nat
  links : Nat

namespace Socket
variable (s : Socket) (a b : Bool)

def g := Dart.distance s.c a
def h := (s.g a-1)/2
def travel := 2*s.c.period+s.slack
def contact := s.time+s.travel
def visit := s.contact+13
def station : Int := 231+247*↑s.visit+429*↑s.links
def upper := s.station+↑s.travel+14
def lower := s.upper-↑(s.g a)
def date := due s.visit s.station

theorem positive : 0<s.g a := (Dart.range s.c a).1

theorem limit : s.g a≤2*s.travel := by
  have u : s.g a≤4*s.c.period := (Dart.range s.c a).2
  unfold travel;omega

theorem fits : Fits s.visit s.station := by
  unfold Fits station;omega

def wire : Row := fun i => if i=0-↑(s.g a) then !b else Dart.lane s.c a i
def turn : Row := fun i =>
  if i<0-↑(s.g a)+↑(s.h a) then false else run (s.wire a b) (s.h a) i
def blank := repair (s.wire a b) (s.h a) (0-↑(s.g a)+↑(s.h a)-1) (s.turn a b)
def goal : Row := fun i =>
  if i<0-↑s.travel-2 then Stop.plate s.station (i+s.upper)
  else run (s.blank a b) s.travel i
def patch := repair (s.blank a b) s.travel (0-↑s.travel-3) (s.goal a b)
def board := Beam.east (s.patch a b) s.upper
def seed := Edge.rewind (s.board a b) (s.bound+s.upper) s.time

theorem unchanged : ∀i>(0:Int)-↑(s.g a)+↑(s.h a)-1,s.turn a b i=run (s.wire a b) (s.h a) i :=
  fun _ l => if_neg (by omega)

theorem actual : ∀i>(0:Int)-↑s.travel-3,s.goal a b i=run (s.blank a b) s.travel i :=
  fun _ l => if_neg (by omega)

theorem keep (i : Int) (l : 0-↑(s.g a)≤i) : s.patch a b i=s.wire a b i := by
  have v := s.limit a
  exact ((restore (s.actual a b)).2 0 (Nat.zero_le _) i (by omega)).trans
    ((restore (s.unchanged a b)).2 0 (Nat.zero_le _) i (by omega))

theorem top (i : Int) (l : 0-↑(s.g a)<i) : s.patch a b i=Dart.lane s.c a i := by
  rw [s.keep _ _ _ (by omega),wire,if_neg (by omega)]

theorem band : Dart.Band (s.patch a b) (0-↑(s.g a)) 0 a b := by
  have u := s.positive a
  refine ⟨?_,?_,?_⟩
  · rw [s.top _ _ _ (by omega),Dart.lane,if_neg (by decide),if_pos rfl]
  · rw [s.keep _ _ _ (by omega),wire,if_pos rfl]
  intro i l v
  rw [s.top _ _ _ l,Dart.lane,if_neg (by omega),if_neg (by omega)]

theorem tips (t : Nat) (l : t≤s.h a) :
    Dart.Band (run (s.board a b) t) (s.lower a+↑t) (s.upper-↑t) a b := by
  have u := s.positive a
  obtain ⟨p,q,r⟩ := Dart.passage (s.band a b) t (by unfold h at l;omega)
  unfold board lower
  refine ⟨?_,?_,?_⟩
  · rw [Beam.translate,show s.upper-↑t-s.upper=0-↑t by omega,p]
  · rw [Beam.translate,show s.upper-↑(s.g a)+↑t-s.upper=0-↑(s.g a)+↑t by omega,q]
  intro i j k
  rw [Beam.translate,r _ (by omega) (by omega)]


theorem rolling : Free (run (s.blank a b) s.travel) (0-↑s.travel) a b := by
  have v := s.limit a
  have u := s.positive a
  have r : s.h a≤s.travel := by unfold h;omega
  have w : Dart.Band (s.wire a b) (0-↑(s.g a)) 0 a b := by
    obtain ⟨d,f,q⟩ := s.band a b
    refine ⟨?_,?_,fun i l j => ?_⟩
    · rw [←s.keep _ _ _ (by omega),d]
    · rw [←s.keep _ _ _ (by omega),f]
    rw [←s.keep _ _ _ (by omega),q i l j]
  have y := Dart.passage w (s.h a) (by unfold h;omega)
  have d : 0-↑(s.h a)-2≤(0:Int)-↑(s.g a)+↑(s.h a) := by unfold h;omega
  have j : (0:Int)-↑(s.g a)+↑(s.h a)<0-↑(s.h a) := by unfold h;omega
  have k : Dart.Band (s.turn a b) (0-↑(s.g a)+↑(s.h a)) (0-↑(s.h a)) a b :=
    ⟨(s.unchanged a b _ (by omega)).trans y.1,
      (s.unchanged a b _ (by omega)).trans y.2.1,
      fun i l f => (s.unchanged a b i (by omega)).trans (y.2.2 i l f)⟩
  have z := coast (loose k (fun i l => if_pos l) d j) (s.travel-s.h a)
  rw [show run (s.blank a b) s.travel=run (s.turn a b) (s.travel-s.h a) by
    rw [←(restore (s.unchanged a b)).1,←run_add,Nat.add_sub_of_le r];rfl]
  rwa [show (0:Int)-↑(s.h a)-↑(s.travel-s.h a:Nat)=0-↑s.travel by omega] at z

theorem located : Stop.Gate (run (s.board a b) s.travel) s.station a b := by
  have k (i : Int) : run (s.board a b) s.travel i=s.goal a b (i-s.upper) := by
    rw [board,Beam.translate,patch,(restore (s.actual a b)).1]
  have h := (s.rolling a b).2
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [k,goal,if_pos (by unfold upper;omega),Int.sub_add_cancel]
  · rw [k,k,show s.station+14-2-s.upper=0-↑s.travel-2 by unfold upper;omega,
      show s.station+14-1-s.upper=0-↑s.travel-1 by unfold upper;omega,
      s.actual _ _ _ (by omega),s.actual _ _ _ (by omega)]
    exact h.1
  intro v
  rw [k,show s.station+14-s.upper=0-↑s.travel by unfold upper;omega,
    s.actual _ _ _ (by omega)]
  exact h.2 v

end Socket

end Rule30.Copper.GuardReel
