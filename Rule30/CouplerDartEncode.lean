import Rule30.CouplerDartRead
import Rule30.CopperDartEncode

/-! A literal finite initial patch with both endpoints determined by
the source index alone. Both exteriors are fixed. -/
namespace Rule30.Coupler.FixedPair
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age parse Move)
open Queue.Tower.Sentry.Canal
open Copper
open Copper.Dart (Ray Socket distance lane Ready flight placement sample latency)
open Duo (active negative)
open Ruler (frame)
open Repetition
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Flag (program detected)
open Fuse (input count epoch strobe current payload)
set_option maxRecDepth 4096

variable (n : Nat) (a b : Bool)

def encoding : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start w := Dart.first (rig (Fuse.index w)) true+1
  data w :=
    let s := rig (Fuse.index w)
    let a := Fuse.selectA w
    let b := Fuse.selectB w
    List.ofFn fun i : Fin (Dart.final s true-Dart.first s true).toNat =>
      seed s a b (Dart.first s true+1+↑i.val)

theorem fixed :
    encoding.start (input n a b)=Dart.first (rig n) true+1 ∧
      (encoding.data (input n a b)).length=
        (Dart.final (rig n) true-Dart.first (rig n) true).toNat := by
  simp only [encoding,Fuse.indexInput,List.length_ofFn,and_self]

theorem left (s : Socket) (u v : Bool) : Lower (seed s u v) (Dart.first s true) 0 :=
  (Coupler.downstream (source s u v) (13-Dart.leftPhase s true%13)).phase
    (by unfold Dart.leftPhase;omega)

theorem assembled (w : Word) :
    encoding.row w=seed (rig (Fuse.index w)) (Fuse.selectA w) (Fuse.selectB w) := by
  let s := rig (Fuse.index w)
  let u := Fuse.selectA w
  let v := Fuse.selectB w
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  by_cases h : i≤Dart.first s true
  · rw [if_pos (show i<Dart.first s true+1 by omega),Queue.Tower.Sentry.Canal.wall_read]
    have z := left s u v (Dart.first s true+1-i-1).toNat
    rw [show Dart.first s true-↑(Dart.first s true+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (show ¬i<Dart.first s true+1 by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show Dart.first s true+1+↑(i-(Dart.first s true+1)).toNat=i by omega]
  rename_i z
  simp only [List.length_ofFn] at z
  change ¬(i-(Dart.first s true+1)).toNat<
    (Dart.final s true-Dart.first s true).toNat at z
  have r : Dart.final s true<i := by omega
  rw [support s u v i r];simp [Period.read]

theorem encoded : encoding.row (input n a b)=start n a b := by
  rw [assembled,Fuse.indexInput,(Fuse.selectInput n a b).1,(Fuse.selectInput n a b).2.1]
  rfl

theorem acquired : run (encoding.row (input n a b)) (tick n)=target (rig n) a b := by
  rw [encoded,start,tick,installed]

theorem singleSite (u : Bool) (i : Int) (l : i≠(rig n).upper true) :
    run (encoding.row (input n a b)) (tick n) i=
      run (encoding.row (input n u b)) (tick n) i := by
  rw [acquired,acquired,sameExceptHead _ _ _ u _ l]

end Rule30.Coupler.FixedPair
