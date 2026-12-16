import Rule30.CompassBellApertureSevenSoundPortRivetRepriseTrail

/-! The earlier head is a cause of the tested downstream cell,
which in turn controls the time of the first report. Its erasure
preserves the whole upper corridor of the second retry. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise.Compact
open Fast (Top Clock)
open Watched.Control.Motion.Vault (Ray.walk)

variable (n : Nat)

def track (y : Nat → Row) (t : Nat) : Row := fun i=>y t (i+↑t)
def link := root n+844

theorem literal : board n true (root n+20)=true ∧ board n false (root n+20)=false :=
  ⟨(contacts n true).1,(contacts n false).1⟩

theorem ordinaryHigh :
    run (board n false) 98 (root n+15+98)=true ∧
      ¬(sender n false).parse ((sender n false).row 49) 3 [true]=true := by
  refine ⟨(contacts n false).2.1,?_⟩
  rw [Clock.parse,(sender n false).test,show (sender n false).E=5 from rfl]
  decide +kernel

theorem erasedAt :
    (∀i<869,erase n i=run (seed n) i) ∧
    erase n 869=Sentry.flip (run (seed n) 869) (link n) := by
  refine ⟨fun _ h=>if_pos h,?_⟩
  rw [erase,change,if_neg (by decide),Nat.sub_self,run,
    show low n+↑(869:Nat)+↑(2174:Nat)=link n by unfold link root;omega]

theorem probeAt :
    (∀i<882,double n i=erase n i) ∧
    double n 882=Sentry.flip (erase n 882) (root n+882) := by
  refine ⟨fun _ h=>if_pos h,?_⟩
  rw [double,change,if_neg (by decide),Nat.sub_self,run,
    show low n+↑(882:Nat)+↑(2199:Nat)=root n+882 by unfold root;omega]

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4096

theorem downstream :
    run (seed n) 869 (link n)=true ∧ call n 98 15 869 (link n)=false ∧
      erase n 869 (link n)=false := by
  have a : run (seed n) 869 (link n)=true := by
    rw [show link n=low n+↑(869:Nat)+↑(2174:Nat) by unfold link root;omega,
      Fork.advance (surface n)]
    decide +kernel
  refine ⟨a,?_,?_⟩
  · have q := ((baseTrack n).advance 98).switch 2214 (by decide)
    have s := (q.advance 771).exposed
    have f : call n 98 15=change n (run (seed n)) 98 2214 := by
      funext i
      rw [call,Pin.change,change,
        show root n+↑(15:Nat)+↑(98:Nat)=low n+↑(98:Nat)+↑(2214:Nat) by unfold root;omega]
    rw [f,show link n=low n+↑(0+98+771:Nat)+↑(2174:Nat) by unfold link root;omega,s]
    decide +kernel
  rw [(erasedAt n).2,Sentry.flip,Tower.trial,if_pos rfl,a]
  rfl

theorem upper (t : Nat) (i : Int) (h : root n-25<i) :
    track (erase n) t i=track (run (seed n)) t i := by
  by_cases l : t<869
  · rw [track,track,(erasedAt n).1 _ l]
  have e : ∀j>link n,Sentry.flip (run (seed n) 869) (link n) j=run (seed n) 869 j := by
    intro j g
    rw [Sentry.flip,Tower.trial,if_neg (by omega)]
  rw [track,erase,change,if_neg l,
    show low n+↑(869:Nat)+↑(2174:Nat)=link n by unfold link root;omega,
    Pin.east e _ _ (by unfold link;omega),←run_add,show 869+(t-869)=t by omega]
  rfl

set_option maxRecDepth 19000 in
set_option maxHeartbeats 4000000 in
private theorem precision : (sender n true).tap 12=root n-12 := by
  have a : Top (sender n true).x (low n+↑(2187:Nat)) (patch >>> 2187) := (surface n).higher _
  have h := (sender n true).locate a 12 (by
    rw [show (sender n true).P=2 by rfl]
    decide +kernel)
  rw [h]
  unfold root
  omega

theorem preserved :
    let c := sender n true
    c.parse (track (erase n) 882) 6 [true]=true ∧
      track (erase n) 882 (c.tap 7)=true := by
  let c := sender n true
  have p : c.parse (track (run (seed n)) 882) 6 [true]=true := (command n 2).1
  have e : c.tap (Fast.precision 6 [true])=root n-12 := precision n
  refine ⟨?_,?_⟩
  · rw [Clock.parse,Clock.check,Clock.band] at p ⊢
    intro i a l
    rw [e] at a
    rw [upper _ _ _ (by omega)]
    exact p i (by rw [e];omega) l
  rw [(taps n true).2.2,show (if true then 0 else 5 : Nat)=0 from rfl,
    Int.natCast_zero,Int.add_zero,upper _ _ _ (by omega)]
  exact (contacts n true).2.2

end Reprise.Compact

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
