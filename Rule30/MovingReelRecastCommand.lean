import Rule30.MovingReelRecastReturn

/-!
Extend the phase-five calculation of Coupler.Beacon.exposed from
one designated offset to every slot of the active sweep.
-/
namespace Rule30.MovingReel.Recast
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (machine)
open Coupler.Return (table prog begin atStep out standing)
open Coupler.Beacon (Fires)
open Weave (Machine clock)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state)
set_option maxHeartbeats 420000
set_option maxRecDepth 7000

def command (P u : Word) (k i : Nat) := clock (table P) (false,u) k+(8*i+1)

variable {u v P : Word} {r h k i : Nat} {b : Bool}

theorem phase (e : (machine P).state (false,u) k=(true,v)) (g : v[i]?=some b) :
    Fires P u (command P u k i) b := by
  let n := clock (table P) (false,u) k
  have y : iterateSource CTS.next (begin P u) n=DoubleRelay.Bobbin.Weave.start (table P) (true,v) := by
    rw [begin,show n=clock (table P) (false,u) k from rfl,table,Machine.reached,e]
  have l : i<v.length := by
    apply Nat.lt_of_not_ge;intro a
    rw [List.getElem?_eq_none a] at g;contradiction
  let w := v.take i
  let t := v.drop (i+1)
  have m : v=w++b::t := by
    rw [List.getElem?_eq_getElem l] at g
    unfold w t
    rw [←Option.some.inj g,←List.drop_eq_getElem_cons l,List.take_append_drop]
  have d : w.length=i := by rw [show w=v.take i from rfl,List.length_take,Nat.min_eq_left (by omega)]
  let tail := DoubleRelay.Bobbin.Weave.input t++DoubleRelay.Bobbin.Weave.middle (w.flatMap ((table P).write true))
  have f : iterateSource CTS.next (begin P u) (n+8*i)=
      ⟨DoubleRelay.Bobbin.Weave.slot true,DoubleRelay.Bobbin.Weave.letter b++tail⟩ := by
    rw [Code.plus,y,m,←d]
    have z := Code.passBy (p:=prog P) (DoubleRelay.Bobbin.Weave.slot true) (DoubleRelay.Bobbin.Weave.input w) (DoubleRelay.Bobbin.Weave.input (b::t))
    unfold prog at z
    rw [DoubleRelay.Bobbin.Weave.written,DoubleRelay.Bobbin.Weave.length,DoubleRelay.Bobbin.Weave.fixed] at z
    rw [DoubleRelay.Bobbin.Weave.start]
    dsimp only
    rw [show DoubleRelay.Bobbin.Weave.input (w++b::t)=DoubleRelay.Bobbin.Weave.input w++DoubleRelay.Bobbin.Weave.input (b::t) from List.flatMap_append,z]
    simp only [tail,DoubleRelay.Bobbin.Weave.input,List.flatMap_cons,List.append_assoc]
  let rest := List.replicate 6 false++tail++(if b then [] else out P false)
  have a : (state (prog P) (DoubleRelay.Bobbin.Weave.input u) (n+(8*i+1))).phase.val=5 ∧
      atStep P u (n+(8*i+1))=b::rest ∧
      atStep P u (n+(8*i+1)+1)=rest++(if b then out P true else []) := by
    change (iterateSource CTS.next (begin P u) _).phase.val=_ ∧
      (iterateSource CTS.next (begin P u) _).tape=_ ∧ (iterateSource CTS.next (begin P u) _).tape=_
    rw [←Nat.add_assoc,Code.plus,f,Code.plus _ (n+8*i+1) 1,Code.plus,f]
    cases b <;> simp only [rest,Bool.false_eq_true,if_true,if_false,List.append_nil] <;>
      exact ⟨rfl,rfl,rfl⟩
  exact ⟨standing _ _ (n+(8*i+1)) (by rw [a.2.1];simp),a.1,rest,a.2⟩

theorem allCommands (p : (machine P).state (false,u) (h+1)=(true,v))
    (f : Active u r h v true) (l : i<v.length) :
    let z := port u r h
    valid z i=true ∧ Fires P u (command P u (h+1) i) (data z i) ∧
    Stores (run z (143*(i+1))) (v.drop (i+1)) (rest u r h) := by
  have d := (f.returns rfl).read (List.getElem?_eq_getElem l)
  exact ⟨d.1,by rw [d.2.1];exact phase p (List.getElem?_eq_getElem l),d.2.2⟩

end Rule30.MovingReel.Recast
