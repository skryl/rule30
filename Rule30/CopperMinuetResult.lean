import Rule30.CopperMinuetArrival

/-! On compiled Mirror a fixed calendar suffices for the scheduled physical sender. The requested rank selects an installation. Contacts on separate installations must not be counted as repeated direct launches on a single orbit. -/
namespace Rule30.Copper.Minuet
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Aria (headSite rig experiment edited clock observed)
open Bellows (listen)

structure Contact (x y j : Nat) : Prop where
  live : Ready x y j
  designated : (rig j x y).command=j
  literal : run (Aria.row j x y) (Aria.date j x y j) (headSite j x y j)=true
  direct : Aria.date j x y j=(rig j x y).tick ∧ headSite j x y j=Chant.port (rig j x y)
  tape : Refrain.accepts (clock j x y) (rig j x y).width (observed j x y j) j Aria.singleton=true
  time : Aria.date j x y j<Chant.due (rig j x y)-12 ∧
    Chant.due (rig j x y)+1<Aria.date j x y (j+1)
  first : Watched.Control.First (Aria.row j x y) (Chant.due (rig j x y))
  alarm : listen (Aria.row j x y) (Chant.due (rig j x y)-12)
  early : ∀t,t<Chant.due (rig j x y)-12 → ¬listen (Aria.row j x y) t
  rejected :
    ∀w,Refrain.accepts (clock j x y) (rig j x y).width (edited j x y) j (true::w)=false
  quiet : ∀t,¬Watched.alarm.fires (experiment j x y t) ∧
    ∀i : Nat,experiment j x y (t+13) (0-↑i)=experiment j x y t (0-↑i)

theorem send {x y j : Nat} (h : Ready x y j) : Contact x y j := by
  obtain ⟨w,b,c⟩ := Aria.ring j x y (active h)
  refine ⟨h,slot h,raw h,⟨launch h,site h⟩,?_,⟨?_,before h⟩,w,b,c,invalid h,off h⟩
  · exact ((Aria.execution j x y j).1 _ _).mpr ⟨rfl,(size h).symm⟩
  rw [launch h,Chant.due]
  omega

theorem contacts (r x y k : Nat) :
    Double (Aria.value r x y) k ↔ Contact x y (20*k) := by
  have g : Double (Aria.value r x y) k ↔ Ready x y (20*k) := by
    have a : Ready x y (20*k) ↔ (20*k%4=0 ∧ High (Scale.initial x y) (20*k) ∧
        High (Scale.initial x y) (20*k+20)) :=
      witness (Track.Latch.Script.correct Track.Mirror.program (Track.Mirror.start x y))
    rw [a,and_iff_right (show 20*k%4=0 by omega)]
    simp only [Double,Nat.mul_succ,High,Aria.head r x y,Option.some.injEq]
  exact g.trans ⟨send,Contact.live⟩

theorem all_late (x y : Nat) :
    Track.Mirror.halts x y ↔ ∃N,∀k,N≤k → Contact x y (20*k) := by
  constructor
  · intro h
    have z := script Track.Mirror.program (Track.Mirror.start x y)
    obtain ⟨N,q⟩ := z.permanent h
    refine ⟨N,fun k l => send ?_⟩
    exact (z.exactTime false _).mp ((q false (20*k) (by omega)).mpr (by omega))
  rintro ⟨N,u⟩
  exact (Track.Mirror.decides x y).mpr (active (u N (Nat.le_refl N)).live)

theorem control {x y : Nat} (h : x<y) :
    ∃N,∀k,N≤k → let j := 20*k
      Contact x y j ∧ rig j x y=rig j y x ∧ Aria.delta j x y=Aria.delta j y x ∧
      ∀t,¬Watched.alarm.fires (run (Aria.row j y x) t) ∧ ¬listen (Aria.row j y x) t := by
  obtain ⟨N,e⟩ := (all_late x y).mp ((Track.Mirror.decides x y).mpr (Nat.le_of_lt h))
  exact ⟨N,fun k l => ⟨e k l,(Aria.swapped _ _ _).1,(Aria.swapped _ _ _).2,
    Aria.quietControl h _⟩⟩

end Rule30.Copper.Minuet
