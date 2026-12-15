import Rule30.WatchHeadSieveCycle

/-! A stationary refinement of the five-site receiver. The low seven
sites of this pattern exclude a closed set of silent prefixes. At a
trip the only further test is on seven sites to the right. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
open Watched.Control (clock build)

def guarded : Detector :=
  ⟨7,List.ofFn fun i : Fin 27 => (0x12ae8f:Nat).testBit i.val,by decide⟩

theorem compare (v : Watched.Control.Rail) (x : Nat) :
    guarded.fires (build v x) ↔ x/2^6%2^27=0x12ae8f := by
  unfold Detector.fires guarded
  simp only [List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  have len : (List.ofFn (fun i : Fin 27 => (0x12ae8f:Nat).testBit i.val)).length=27 :=
    List.length_ofFn
  rw [←Nat.shiftRight_eq_div_pow]
  have e (i : Nat) : build v x (7+↑i)=(x >>> 6).testBit i := by
    rw [Nat.testBit_shiftRight,show (7:Int)+↑i=1+↑(6+i:Nat) by omega,Watched.Control.right]
  simp only [e]
  constructor
  · intro h
    have a : Watched.Match (x >>> 6) 0x12ae8f 27 := fun j hj => h ⟨j,by omega⟩
    exact a.clip.trans (by decide)
  rintro h ⟨j,l⟩
  change (x >>> 6).testBit j=(0x12ae8f:Nat).testBit j
  rw [←h,Nat.testBit_mod_two_pow,decide_eq_true (by omega : j<27),Bool.true_and]

theorem refines {x : Row} (h : guarded.fires x) : raw.fires x := by
  rintro ⟨i,hi⟩
  change i<5 at hi
  match i with
  | 0 => exact h ⟨15,by decide⟩
  | 1 => exact h ⟨16,by decide⟩
  | 2 => exact h ⟨17,by decide⟩
  | 3 => exact h ⟨18,by decide⟩
  | 4 => exact h ⟨19,by decide⟩
  | _+5 => omega

theorem result {z : Nat} (a : allowed z) (b : gate z=true) :
    run (station z) 16=build (Watched.Control.ground 16) (whole z 16) ∧
    whole z 16 >>> 26=upper z 16 ∧ whole z 16%2^26=0xaba3fa := by
  obtain ⟨f,g,h⟩ := stage a (t:=15) (by decide) (.inl (by decide))
  obtain ⟨u,v,_,_⟩ := follows (by decide) f
  rw [gate,←g,Nat.testBit_shiftRight] at b
  rw [show 16=15+1 by decide,run,h,Sentry.step _ _ u,show whole z (15+1)=Watched.tick (clock 15) (whole z 15) by rfl,upper,strip,v,g]
  refine ⟨rfl,rfl,?_⟩
  have r : whole z 15%2^27=0x5aa6e4a := by
    have k : whole z 15%2^26=0x1aa6e4a := f.1
    have j : (whole z 15 >>> 26).testBit 0=true := by rw [Nat.testBit_shiftRight];exact b
    rw [Nat.shiftRight_eq_div_pow,Nat.testBit_zero] at j
    simp only [decide_eq_true_eq] at j
    omega
  have m := ((Watched.initial (whole z 15) 27).tick (n:=26) (clock 15)).clip
  rw [r] at m
  exact m.trans (by decide)

theorem qualified {z : Nat} (a : allowed z) :
    guarded.fires (run (station z) 16) ↔ gate z=true ∧ upper z 16%128=1 := by
  cases b : gate z with
  | false =>
    exact ⟨fun f => False.elim (absent a (by decide) (.inr b) (refines f)),
      fun g => False.elim (Bool.false_ne_true g.1)⟩
  | true =>
    obtain ⟨e,s,k⟩ := result a b
    rw [e,compare,←s,Nat.shiftRight_eq_div_pow,and_iff_right rfl]
    omega

theorem first {z : Nat} (a : allowed z) (b : gate z=true) (c : upper z 16%128=1) :
    guarded.fires (run (station z) 16) ∧ ∀ t<16, ¬guarded.fires (run (station z) t) :=
  ⟨(qualified a).mpr ⟨b,c⟩,fun _ l g => (hit a b).2 _ l (refines g)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
