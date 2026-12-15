import Rule30.WatchHeadCanalPrimeWireArrival

/-! A single receiver pin after arbitrary travel. On all sixteen
histories its high setting prevents every future request. At any
positive distance its low setting makes the first request exactly
one cycle later, with no need to change any other site. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime.Wire
open Packet

private theorem highTest : verify locked 22 4 [0x30fb]=true := by decide +kernel
private theorem lowTest : verify hot 20 4 [0x395b]=true := by decide +kernel

private theorem effect {x : Row} {z r : Nat} {v : Bool}
    (h : Has x 1 16 z)
    (p : ∀i : Fin 16,r.testBit i.val=if i.val=5 then v else z.testBit i.val) :
    Has (trial x 6 v) 1 16 r := by
  intro i l
  have a := p ⟨i,l⟩
  simp only [trial,show (1:Int)+↑i=6 ↔ i=5 by omega,←h _ l]
  exact a

private theorem stays {x : Row} (h : Lower x 0 4) (v : Bool) :
    Lower (trial x 6 v) 0 4 := by
  intro i
  rw [trial,if_neg (by omega),h]

theorem fixedOff {x : Row} (h : contact x 0) : Off (trial x 6 true) 0 :=
  quiet (s:=[0x30fb]) (stays h.1 true) (effect (r:=0x30fb) h.2 (by decide +kernel)) (by simp) highTest

theorem fixedOn {x : Row} (h : cold x) : First (trial x 6 false) 0 20 :=
  alarm (s:=[0x395b]) (stays h.1 false) (effect (r:=0x395b) h.2 (by decide +kernel)) (by simp) lowTest

variable (n : Nat) (w : Chime.Input)

def wait := if n=0 then delay w else 20

theorem high : Off (send n w true) 0 := by
  by_cases h : w=Chime.key
  · rw [h]
    exact fixedOff (primeAt n)
  have a : receive n w 6=true := by
    cases z : receive n w 6
    · exact False.elim (h ((readout n w).2.mp z))
    rfl
  rw [send,←a,identity,receive,Chime.history,Chime.splice,if_neg (by unfold time;omega)]
  intro j k
  have f := Chime.veto n w h (n+j) (time n-170+k)
  rw [run_add,show site n-41*↑(n+j:Nat)=0-41*↑j by unfold site;omega] at f
  exact f

theorem low : First (send n w false) 0 (wait n w) := by
  cases n with
  | zero =>
    rw [send,receive,show time 0=1148 from rfl,←timing]
    exact (localControl 0 w).2.2.2.2
  | succ n =>
    rw [wait,if_neg (by omega)]
    by_cases h : w=Chime.key
    · rw [h,send,←(readout _ _).2.mpr (rfl : Chime.key=Chime.key),identity,
        receive,Chime.ordinaryRoute]
      obtain ⟨u,v⟩ := Chime.first (n+1)
      rw [show Chime.stamp (n+1)=time (n+1)+20 by unfold time Chime.stamp;omega,run_add] at u
      refine ⟨(atZero _).mp u,?_⟩
      intro i l e
      exact v (time (n+1)+i) (by unfold time Chime.stamp;omega)
        (by rw [run_add];exact (atZero _).mpr e)
    exact fixedOn (coldAt _ _ (by omega) h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime.Wire
