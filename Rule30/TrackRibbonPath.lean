import Rule30.TrackRibbonReset

/-! Link the local packet certificates to the original Rule 30 orbit.
All addresses and dates depend only on the length and the column. -/
namespace Rule30.TrackRibbon
open Watched.Control.Seven.Edge.Sound
open RelayGate
open Rule30.Two.Feedback.Five (State Live eval)
set_option Elab.async false
set_option maxRecDepth 2500

def focus (x : Row) (n j : Nat) : Row := fun i =>
  run x (Fold.letter j) (i- -(Fold.address n j+1))

def pending (x : Row) (n j : Nat) (w : List Bool) (s : State) :=
  Live (focus x n j) (Fold.stream w ++ [true]) (release.load (answer 196 (Fold.total n))) s

theorem raw (x : Row) (n j d : Nat) (i : Int) :
    run (focus x n j) d i=run x (Fold.letter j+d) (Fold.address n j+1+i) := by
  unfold focus
  rw [Recurrent.translate,←run_add]
  exact congrArg _ (by omega : i- -(Fold.address n j+1)=Fold.address n j+1+i)

theorem align (x : Row) (n j : Nat) :
    RelayGate.board x 196 (Fold.total n) (Fold.depth j)=focus x n j := by
  funext i
  rw [RelayGate.board,focus,show 196+39*Fold.depth j=Fold.letter j by unfold Fold.letter Fold.depth;omega]
  apply congrArg (run _ _)
  unfold Fold.address Fold.total Fold.depth zero port stage shift ticks Shell.base Shell.distance
    Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.site
  omega

theorem initial (v : List Bool) :
    pending (Penta.Parity.board v) v.length 0 v (Fold.start true) := by
  have q := Fold.prepared v true true
  have l := Fold.size v true
  have z : Fold.script v true=Fold.body []++(Fold.stream v++[true]) := by
    rw [←Penta.Parity.split,List.nil_append]
  rw [z] at q l
  have h := RelayGate.launch q l
  rw [Fold.span,List.length_nil,align,(Fold.geometry _).1,Fold.contact] at h
  rw [Penta.Parity.layout]
  exact h

variable {x : Row} {n j : Nat} {u v : List Bool} {s : State} {a : Bool}

theorem move (x : Row) (n j : Nat) (w : List Bool) :
    Recurrent.frame (focus x n j) (3*(Fold.stream w).length)=focus x n (j+w.length) := by
  funext i
  rw [Recurrent.frame,Fold.width,raw,
    show Fold.letter j+13*(3*(5*w.length))=Fold.letter (j+w.length) by unfold Fold.letter;omega,
    focus]
  apply congrArg (run _ _)
  unfold Fold.address;omega

theorem pending.skip (h : pending x n j (u++v) s) :
    pending x n (j+u.length) v (eval (Fold.stream u) s) := by
  unfold pending at h ⊢
  rw [show Fold.stream (u++v)=Fold.stream u++Fold.stream v by
    simp [Fold.stream,List.flatMap_append],List.append_assoc] at h
  have q := h.execute
  rwa [move] at q

theorem pending.read (h : pending x n j (a::u) s) (e : Fold.holds true s=true) :
    sample (focus x n j)=shown a (Fold.on true s) :=
  gate (u:=false::false::false::false::(Fold.stream u++[true])) h e

theorem pending.finish (h : pending x n n [] s) (e : Fold.holds true s=true) :
    Shell.At x (Fold.endAt n) 0 (!Fold.on true s) := by
  have f : RelayGate.accept (eval [true] s)=(!Fold.on true s) := by
    revert e
    exact (show ∀r : State,Fold.holds true r=true →
      RelayGate.accept (eval [true] r)=(!Fold.on true r) by decide +kernel) s
  have q : Live (focus x n n) [true] (release.load (answer 196 (Fold.total n))) s := h
  obtain ⟨g,r⟩ := discharge q.finish
  let b := Shell.base (Fold.endAt n) 0
  have t (i : Int) :
      release.turn (Recurrent.frame (focus x n n) (3*[true].length)) i=
        run x (Fold.endAt n) (i+(b+33)) := by
    change run (fun j => run (focus x n n) 39 (j-18)) 6 (i+6-8)=_
    rw [Recurrent.translate,←run_add,raw,
      show Fold.letter n+(39+6)=Fold.endAt n by unfold Fold.letter Fold.endAt;omega]
    apply congrArg (run _ _)
    unfold b
    rw [(Fold.geometry n).2.2.1]
    unfold Fold.address Fold.feedback;omega
  have d (i : Int) (l : i<b+33) :
      run x (Fold.endAt n) i=Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.lay
        b 6 Shell.plate i := by
    have m := g (i-(b+33)) (by omega)
    rw [t,answer,Int.sub_add_cancel,port,(Fold.geometry _).2.1] at m
    exact m.trans (by rw [show Shell.base (Fold.endAt n) 0=b from rfl,Int.sub_add_cancel])
  change Shell.Input (run x (Fold.endAt n)) b _
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rw [d _ (by omega)]
    exact Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.lower _ _ _ i
  · intro i l
    rw [d _ (by omega)]
    exact (Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.upper _ _ _ i).symm
  rw [t,Int.zero_add,f] at r
  exact r

end Rule30.TrackRibbon
