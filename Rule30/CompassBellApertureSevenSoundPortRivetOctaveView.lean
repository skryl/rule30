import Rule30.CompassBellApertureSevenSoundPortRivetOctaveBank
import Rule30.CompassBellApertureSevenSoundPortRivetOctaveHead

/-! Every read uses a single current row. For a generated
block the first head and first displayed write come directly
from the active register circuit. Long suffixes and the earlier
appended blocks use the spare moving copy. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Octave
open Compass.Pulse (Word)

def opening (s : Ink) (w : Word) (k : Nat) : Word :=
  if k<8*w.length then
    let i:=k/8
    block s (w[i]?.getD false)
      (input s (w.drop (i+1))++(w.take i).flatMap (fresh s)) (k%8)
  else close s (w.flatMap (fresh s)) (k-8*w.length)

def now (x : Row) (b : Int) (s : Ink) (d : Bool) (v : Word) (r : Nat) : Word :=
  let a:=if r=0 then x (b-2) else d
  (fresh s a).drop r ++ v ++
    (if r=0 then [] else if r=1 then output x b else spent s d)

def generatedView (x : Row) (s : Ink) (w : Word) (j : Nat) : Word :=
  if j<8*w.length then
    let i:=j/8
    now x (place w.length i) s (w[i]?.getD false)
      (second s (w.drop (i+1))++(w.take i).flatMap (spent s)) (j%8)
  else (tail s).drop (j-8*w.length) ++ w.flatMap (spent s)

def earlyView (x : Row) (m k : Nat) : Word :=
  let s:=ink x m k
  let w:=screen x m k
  if k<start m then opening s w k else if k<batch m then
    generatedView x s w (k-start m)
  else pending s w (k-batch m)

variable {w : Word} {k i r : Nat}

theorem openRead (w : Word) (l : k<start w.length) :
    opening bits w k=(current w k).tape := by
  rw [opening]
  split
  · rename_i h
    have g : k/8<w.length := by omega
    have a := stockInside (w.take (k/8)) (w.drop (k/8+1)) w[k/8] (r:=k%8) (by omega)
    rw [←decompose g,List.length_take,Nat.min_eq_left (by omega),Nat.div_add_mod] at a
    dsimp only
    rw [a,List.getElem?_eq_getElem g];rfl
  have a := trailer w (r:=k-8*w.length) (by unfold start at l;omega)
  rw [show 8*w.length+(k-8*w.length)=k by omega] at a
  rw [a];rfl

theorem issued (w : Word) (l : i<w.length) (g : r<8) (v : Word) :
    now (run (board w) (writeAt w.length i+r)) (place w.length i)
      bits w[i] v r=gate bits w[i] w[i] v r := by
  have a := writesAt (initial w) l
  dsimp only at a
  rw [now,gate]
  by_cases e : r=0
  · rw [e,Nat.add_zero,if_pos rfl,if_pos rfl,if_neg (by decide : ¬1≤0)]
    exact congrArg (fun d=>(fresh bits d).drop 0++v++[]) a.1
  rw [if_neg e,if_neg e,if_pos (by omega : 1≤r)]
  by_cases b : r=1
  · rw [b,if_pos rfl]
    exact congrArg (fun u=>(fresh bits w[i]).drop 1++v++u) a.2.2.2.1
  rw [if_neg b]

theorem genRead (w : Word) (l : k<8*w.length+2) :
    generatedView (run (board w) (start w.length+k)) bits w k=
      (current w (start w.length+k)).tape := by
  rw [generatedView]
  split
  · rename_i h
    have g : k/8<w.length := by omega
    have v : start w.length+k=writeAt w.length (k/8)+k%8 := by unfold writeAt;omega
    have a := freshInside (w.take (k/8)) (w.drop (k/8+1)) w[k/8] (r:=k%8) (by omega)
    rw [←decompose g,List.length_take,Nat.min_eq_left (by omega)] at a
    dsimp only
    rw [v,List.getElem?_eq_getElem g,Option.getD_some,issued _ g (by omega)]
    exact (congrArg CTS.Config.tape a).symm
  rcases (show k=8*w.length ∨ k=8*w.length+1 by omega) with e|e
  · rw [e,(rear w).1,Nat.sub_self];rfl
  rw [e,←Nat.add_assoc,(rear w).2.1,show 8*w.length+1-8*w.length=1 by omega]
  rfl

theorem readEarly (w : Word) (l : k<stop w.length) :
    earlyView (run (board w) k) w.length k=(current w (index w k)).tape := by
  have h : k≤decideAt w.length := by have := wait w.length;omega
  simp only [earlyView,shown _ h,constants _ h]
  split
  · rename_i e
    rw [before (by unfold batch;omega)]
    exact openRead w e
  split
  · rename_i e
    have a := genRead w (k:=k-start w.length) (by unfold batch at e;omega)
    rw [show start w.length+(k-start w.length)=k by omega] at a
    rw [before (by omega)];exact a
  have e : k-batch w.length≤4*w.length := by unfold stop at l;omega
  have a := during (w:=w) e
  rw [show batch w.length+(k-batch w.length)=k by omega] at a
  rw [a,pend]

end Octave

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
