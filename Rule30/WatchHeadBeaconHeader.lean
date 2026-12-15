import Rule30.WatchHeadBeaconBoard
import Rule30.CompassSpanMeasure

/-!
A sentinel beside the last tap identifies its raw gate. The
first high at or below ray −5 suffices. The observer needs
neither an external key length nor an internal tap calibration.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass.Pulse (Word)
open HeadRom (Deck)
open Ruler (frame)
open Counter (tap)

open Rotor.Front.Pair.Compass

def pointer (x : Row) (B : Nat) : Int :=
  -5-↑(Odometer.first (fun i => x (-5-↑i)) B)

def outlet (n t i : Nat) : Int := -↑(gap n)-2*↑(t+1:Nat)+↑(tap i)

def load (x : Row) (n : Nat) := List.ofFn fun i : Fin n => x (outlet n 0 i.val)

theorem quiet (z : Word) (j : Int) (a : marker z.length<j) (b : j≤ -3) :
    model z j=false := by
  rw [model,mount]
  split
  · rw [if_neg (by omega)]
    apply Fanout.blank
    rw [sameLength]
    unfold marker at a
    omega
  rw [HeadEmitter.model,if_neg (by omega),if_neg (by omega),HeadPilot.flat,
    decide_eq_false (by omega)]

theorem delimiter (z : Word) (d : Deck) (s : Nat) (j : Int)
    (a : marker z.length≤j) (l : j≤ -5) :
    live z d s j=decide (j=marker z.length) := by
  have e := near z d s 0 j (by unfold marker at a;unfold width;omega) (by omega)
  rw [Ruler.origin] at e
  rw [e,HeadPilot.tick,Ruler.origin,
    quiet z (j+1) (by omega) (by omega),quiet z (j+2) (by omega) (by omega)]
  simp only [localRule,Bool.false_or,Bool.xor_false]
  by_cases h : j=marker z.length
  · rw [model,mount,if_pos (by omega),if_pos h,decide_eq_true h]
  rw [quiet _ _ (by omega) (by omega),decide_eq_false h]

theorem sentinel (z : Word) (d : Deck) (s B : Nat) (h : Span.covers (live z d s) B) :
    pointer (live z d s) B=marker z.length := by
  have a := space z.length
  have g : marker z.length≤ -5 := by unfold marker;omega
  have u : live z d s (marker z.length)=true :=
    (delimiter _ _ _ _ (Int.le_refl _) g).trans (decide_eq_true rfl)
  let k := (-5-marker z.length).toNat
  have e : -5-↑k=marker z.length := by unfold k;omega
  have l : k≤B := by
    by_cases p : marker z.length< -↑B
    · rw [h _ p] at u;contradiction
    omega
  rw [pointer,Tally.found l]
  · exact e
  · dsimp only
    rw [e,u]
  intro i r
  dsimp only
  rw [delimiter _ _ _ _ (by omega) (by omega),decide_eq_false (by omega)]

theorem port (z : Word) (d : Deck) (s B t : Nat)
    (h : Span.covers (live z d s) B) (a : 0<z.length) :
    pointer (live z d s) B-3-2*↑t=outlet z.length t (z.length-1) := by
  rw [sentinel _ _ _ _ h,outlet,marker]
  have g : Fanout.width z.length=tap (z.length-1)+1 := by
    cases e : z.length with
    | zero => omega
    | succ n => rw [Fanout.width];rfl
  rw [g]
  omega

theorem out (z : Word) (t i : Nat) : outlet z.length t i=cell z (t+1) i := rfl

theorem loaded (z : Word) (d : Deck) (s : Nat) : load (live z d s) z.length=z := by
  apply List.ext_getElem
  · simp [load]
  intro i _ h
  simp only [load,List.getElem_ofFn,out]
  have e := duplicate z d s 0 i h (by decide)
  simp only [Ruler.origin,instant] at e
  exact e

theorem mirrored (z : Word) (d : Deck) (s t i : Nat) (a : i<z.length) (h : t≤2) :
    frame (live z d s) t (outlet z.length t i)=
      frame (live z d s) t (cell z (period z*s+t+1) i) := by
  rw [out,duplicate _ _ _ _ _ a h,far _ _ _ _ _ a]

theorem command (z : Word) (d : Deck) (s t i : Nat) (a : i<z.length) (h : t≤1) :
    let r := outlet z.length t i
    frame (live z d s) t (r-1)=false ∧
    frame (live z d s) (t+1) (r-2)=
      (frame (live z d s) t (r-2) ^^ frame (live z d s) t r) ∧
    frame (live z d s) (t+1) (r-2)=frame (live z d s) (t+1) (outlet z.length (t+1) i) := by
  dsimp only
  have u := tapBound i
  have e := below z (t+1) i a
  have b : frame (live z d s) t (outlet z.length t i-1)=false := by
    rw [out,near _ _ _ _ _ (by unfold width cell tip;omega) (by omega)]
    exact low z (HeadEmitter.model false) _ _ a
  refine ⟨b,?_,?_⟩
  · rw [HeadPilot.tick,show outlet z.length t i-2+1=outlet z.length t i-1 by omega,
      show outlet z.length t i-2+2=outlet z.length t i by omega,b,localRule,Bool.false_or]
  rw [show outlet z.length t i-2=outlet z.length (t+1) i by unfold outlet;omega]

theorem pair (z : Word) (d : Deck) (s i : Nat) (a : i<z.length) :
    let x := live z d s
    let r := outlet z.length 0 i
    frame x 1 (r-2)=(x (r-2) ^^ z[i]) ∧
    frame x 2 (r-4)=(frame x 1 (r-4) ^^ frame x 1 (r-2)) := by
  obtain ⟨_,p,_⟩ := command z d s 0 i a (by decide)
  have h : live z d s (outlet z.length 0 i)=z[i] := by
    have g := duplicate z d s 0 i a (by decide)
    simp only [Ruler.origin,instant] at g
    exact g
  rw [Ruler.origin,h] at p
  have g := (command z d s 1 i a (by decide)).2.1
  dsimp only
  rw [show outlet z.length 1 i=outlet z.length 0 i-2 by unfold outlet;omega,
    show outlet z.length 0 i-2-2=outlet z.length 0 i-4 by omega] at g
  exact ⟨p,g⟩

end Rule30.HeadBeacon
