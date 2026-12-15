import Rule30.WatchHeadBeaconSerial

/-!
On each complete return, all requested actions occur in parallel.
If the first difference between two payloads is at bit i, that
gate receives opposite bits at every tick. This is a statement
about altering the initial encoding, with no later intervention.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass.Pulse (Word)
open Counter (tap)
open Ruler (frame)
open Fanout (observe)

theorem separated (z : Word) (t : Nat) {i j : Nat} (h : i<j) :
    target z t i<target z t j := by
  have := Counter.increasing h
  unfold target cell
  omega

theorem request (z : Word) (x : Row) (s : Nat) (p : 2^z.length ∣ s)
    (i : Nat) (a : i<z.length) :
    toggle z x (s+1) i=z[i] := by
  rw [action _ _ _ _ a,input _ _ _ _ a]
  simp only [Fanout.return_word z s p]

theorem parallel (z : Word) (x : Row) (s : Nat) (p : 2^z.length ∣ s) :
    (List.ofFn fun i : Fin z.length => toggle z x (s+1) i.val)=z := by
  apply List.ext_getElem
  · simp
  intro i _ a
  rw [List.getElem_ofFn,request z x s p i a]

theorem readAll (z : Word) (x : Row) (s i : Nat) (p : 2^z.length ∣ s)
    (l : z.length=i+1) :
    recover i (series z x (s+1) i)=z := by
  rw [reader _ _ _ _ (by omega),Fanout.return_word _ _ p,←l,List.take_length]

theorem opposite {z v : Word} (x y : Row) (s i : Nat) (a : i<z.length) (b : i<v.length)
    (e : z.take i=v.take i) (h : z[i]≠v[i]) :
    toggle z x (s+1) i≠toggle v y (s+1) i := by
  intro d
  rw [action _ _ _ _ a,action _ _ _ _ b,input _ _ _ _ a,input _ _ _ _ b] at d
  have p : (observe z s).take i=(observe v s).take i := by rw [narrow,narrow,e]
  have g : (observe z s).take (i+1)=(observe v s).take (i+1) := by
    rw [List.take_succ_eq_append_getElem (by simpa using a),
      List.take_succ_eq_append_getElem (by simpa using b),p,d]
  rw [narrow,narrow] at g
  have u := inverse s g
  rw [List.take_succ_eq_append_getElem a,List.take_succ_eq_append_getElem b,e] at u
  exact h (List.cons.inj (List.append_cancel_left u)).1

theorem crossing {z v : Word} (x y : Row) (s i : Nat)
    (a : i<z.length) (b : i<v.length) (l : z.length=v.length)
    (e : z.take i=v.take i) (h : z[i]≠v[i]) :
    frame (mount z x) (s+1) (cell z (s+1) i)≠
      frame (mount v y) (s+1) (cell z (s+1) i) := by
  have p := opposite x y s i a b e h
  rw [action _ _ _ _ a,action _ _ _ _ b,value,value] at p
  rwa [show cell v (s+1) i=cell z (s+1) i by unfold cell tip;rw [l]] at p

theorem choose (z : Word) (x : Row) (i : Nat) (a : i<z.length)
    (s : Nat) (p : 2^z.length ∣ s) :
    let t := s+1
    let r := target z t i
    frame (mount z x) (t+1) r=(frame (mount z x) t r ^^ z[i]) ∧
      toggle z x (t+1) i=frame (mount z x) (t+1) r := by
  dsimp only
  have g := request z x s p i a
  rw [action _ _ _ _ a] at g
  refine ⟨?_,?_⟩
  · rw [write _ _ _ _ a,g]
  rw [action _ _ _ _ a,handoff]

end Rule30.HeadBeacon
