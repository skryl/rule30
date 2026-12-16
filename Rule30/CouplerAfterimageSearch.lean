import Rule30.CouplerAfterimageReplay

/-! A periodic gate cannot authenticate an eastern station by
waiting for its first high. After waking, the test may inspect
the full relative row, including sites west of the station. -/
namespace Rule30.Coupler.Afterimage
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
open Current (clock line pin time stamp span epoch station hops Hear Report range)
open Ruler (frame)
open Queue.Flare.Mill (slide slideRun)
open Current (boot offset setup encode origin)
open Chorus (Wake wakeSite)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

open Track.Twin.Fixed (P)
open TrackBeacon.Residue (Stops)

abbrev Test := Int → Nat → Row → Prop

def Search (test : Test) (m L : Nat) (w : Word) :=
  let x := (encode P).row w
  ∃s t,edge P w≤s ∧ L≤t ∧ Wake x s t ∧
    test (s%↑m) (t%m) (slide (run x t) s)

variable {Q u v : Word} {d m : Nat}

theorem originShift (g : boot Q v=boot Q u+d) (s : Int) (t : Nat) :
    slide (run ((encode Q).row u) (d+t)) (s-39*↑d)=slide (run ((encode Q).row v) t) s := by
  rw [Current.installed,Current.installed]
  funext i
  rw [slide,slide,show i+(s-39*↑d)=i+s-39*↑d by omega,episode g]

theorem phase (l : m∣d) (s : Int) : (s-39*↑d)%↑m=s%↑m := by
  obtain ⟨k,rfl⟩ := l
  rw [Int.natCast_mul,Int.mul_left_comm 39,Int.sub_eq_add_neg,←Int.mul_neg,Int.add_mul_emod_self_left]

theorem transfer (test : Test) (L : Nat) (g : boot P v=boot P u+d)
    (a : m∣d) (f : Search test m L v) : Search test m L u := by
  obtain ⟨s,t,p,q,y,z⟩ := f
  refine ⟨s-39*↑d,d+t,?_,by omega,(translated g p).wake y,?_⟩
  · unfold edge offset at *
    rw [g] at p
    omega
  rw [originShift g,phase a]
  obtain ⟨k,e⟩ := a
  rw [show (d+t)%m=t%m by rw [e,Nat.mul_add_mod_self_left]]
  exact z

theorem refute (test : Test) (e : 0<m) (L : Nat) :
    ¬∀x y, Search test m L (tape x y) ↔ Stops ⟨0,x,y⟩ := by
  intro h
  obtain ⟨x,y,d,_,_,_,a,r,g,w⟩ := alternative e L
  exact r ((h x x).mp (transfer test L w a ((h y x).mpr g)))

theorem repeated (test : Test) (e : 0<m) :
    ¬∀x y,(∀L, Search test m L (tape x y)) ↔ Stops ⟨0,x,y⟩ := by
  intro h
  obtain ⟨x,y,d,_,_,_,a,r,g,w⟩ := alternative e 0
  exact r ((h x x).mp (fun L => transfer test L w a ((h y x).mpr g L)))

end Rule30.Coupler.Afterimage
