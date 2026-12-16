import Rule30.CopperDartBounds

/-! The initial finite patch uses the two input selectors, the bounded
rank search and a backward fit. Both exteriors are fixed. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Duo (active negative)
open Flag (program detected)
open Fuse (input stage count pass extraSteps stop epoch strobe current record payload)
set_option maxRecDepth 4096
def leftPhase (s : Socket) (a : Bool) := 2+(s.links-s.contact a)
def first (s : Socket) (a : Bool) : Int := 0-41*↑(13-leftPhase s a%13:Nat)
def final (s : Socket) (a : Bool) := s.bound-s.base a-↑s.time
def selected (sync : Bool) (w : Word) := layout sync (Fuse.index w) (Fuse.selectB w)
def encoding (sync : Bool) : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start w := first (selected sync w) (Fuse.selectA w)+1
  data w :=
    let s := selected sync w
    let a := Fuse.selectA w
    let b := Fuse.selectB w
    List.ofFn fun i : Fin (final s a-first s a).toNat => s.seed a b (first s a+1+↑i.val)

theorem left (s : Socket) (a b : Bool) : Lower (s.seed a b) (first s a) 0 :=
  (Coupler.downstream (s.source a b) (13-leftPhase s a%13)).phase (by unfold leftPhase;omega)

variable (sync : Bool)

theorem assembled (w : Word) :
    (encoding sync).row w=(selected sync w).seed (Fuse.selectA w) (Fuse.selectB w) := by
  let s := selected sync w
  let a := Fuse.selectA w
  let b := Fuse.selectB w
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  by_cases h : i≤first s a
  · rw [if_pos (show i<first s a+1 by omega),Queue.Tower.Sentry.Canal.wall_read]
    have z := left s a b (first s a+1-i-1).toNat
    rw [show first s a-↑(first s a+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (show ¬i<first s a+1 by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    change s.seed a b (first s a+1+↑(i-(first s a+1)).toNat)=s.seed a b i
    rw [show first s a+1+↑(i-(first s a+1)).toNat=i by omega]
  rename_i z
  simp only [List.length_ofFn] at z
  change ¬(i-(first s a+1)).toNat<(final s a-first s a).toNat at z
  have r : final s a<i := by omega
  rw [s.support a b i r];simp [Period.read]

theorem installed (n : Nat) (a b : Bool) :
    (encoding sync).row (input n a b)=seed sync n a b := by
  rw [assembled,selected,Fuse.indexInput,(Fuse.selectInput n a b).1,(Fuse.selectInput n a b).2.1]
  rfl

end Rule30.Copper.Dart
