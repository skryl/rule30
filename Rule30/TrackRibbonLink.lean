import Rule30.TrackRibbonPath

/-! After a one-cell intervention the same literal suffix is still
read in full. The phase at every later position has changed. -/
namespace Rule30.TrackRibbon
open Watched.Control.Seven.Edge.Sound
open RelayGate
open Rule30.Two.Feedback.Five (State Live eval)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
set_option Elab.async false
set_option maxRecDepth 2500

def Posted (x : Row) (n j : Nat) (w : List Bool) (p : Bool) :=
  ∃s : State,pending x n j w s ∧ Fold.holds true s=true ∧ Fold.on true s=p

/-- A diagnostic restart two ticks past the literal. -/
def edited (x : Row) (n j : Nat) :=
  Recurrent.toggle (run x (Fold.letter j+2)) (Fold.address n j+2)

/-- Only a tool for reusing the absolute time axis in proofs. -/
def prior (x : Row) (n j : Nat) :=
  Canal.Latch.fit x (Fold.letter j+2) (Fold.address n j+2) (edited x n j)

theorem agrees (x : Row) (n j : Nat) : run (prior x n j) (Fold.letter j+2)=edited x n j := by
  funext i
  rw [prior,(Canal.Latch.fitted _ _ _ _).1]
  change (if i≤Fold.address n j+2 then edited x n j i else _)=_
  split
  · rfl
  rw [edited,Recurrent.toggle,if_neg (by omega)]

theorem resumed (x : Row) (n j d : Nat) :
    run (edited x n j) d=run (prior x n j) (Fold.letter j+2+d) := by rw [run_add,agrees]

theorem located (x : Row) (n j : Nat) :
    cut (focus x n j)=fun i => edited x n j (i- -(Fold.address n j+1)) := by
  funext i
  rw [cut,Recurrent.toggle,raw,edited,Recurrent.toggle,
    show Fold.address n j+1+i=i- -(Fold.address n j+1) by omega]
  simp only [show (i- -(Fold.address n j+1)=Fold.address n j+2) ↔ i=1 by omega]

variable {x : Row} {n j : Nat} {u v : List Bool} {a p : Bool}

theorem Posted.skip (h : Posted x n j (u++v) p) :
    Posted x n (j+u.length) v (p ^^ Fold.parity u) := by
  obtain ⟨s,l,q,rfl⟩ := h
  have g := Fold.scan true u s q
  exact ⟨_,l.skip,g.1,by simpa using g.2⟩

theorem Posted.read (h : Posted x n j (a::u) p) :
    sample (focus x n j)=shown a p := by
  obtain ⟨s,l,q,rfl⟩ := h
  exact l.read q

theorem Posted.endAt (h : Posted x n j u p) (l : j+u.length=n) :
    Shell.At x (Fold.endAt n) 0 (!(p ^^ Fold.parity u)) := by
  have q := Posted.skip (u:=u) (v:=[]) (x:=x) (n:=n) (j:=j) (p:=p) (by simpa using h)
  rw [l] at q
  obtain ⟨s,g,e,f⟩ := q
  rw [←f]
  exact g.finish e

theorem armed (w : List Bool) : Posted (Penta.Parity.board w) w.length 0 w false :=
  ⟨_,initial w,rfl,rfl⟩

theorem pressed (u v : List Bool) :
    Posted (Penta.Parity.board (u++v)) (u++v).length u.length v (Fold.parity u) := by
  simpa using (armed (u++v)).skip

theorem pending.delete (h : pending x n j (true::u) 0) :
    pending (prior x n j) n (j+1) u 0 := by
  let w := false::false::false::false::(Fold.stream u ++ [true])
  have e : Live (resume (focus x n j)) w (release.load (answer 196 (Fold.total n))) 3 :=
    restored h
  have g := e.execute (u:=[false,false,false,false]) (v:=Fold.stream u++[true])
  have c : Recurrent.frame (resume (focus x n j)) (3*[false,false,false,false].length)=
      focus (prior x n j) n (j+1) := by
    funext i
    change run (fun k => run (cut (focus x n j)) 37 (k-18)) 156 (i-72)=_
    rw [located,Recurrent.translate,←run_add,Recurrent.translate,resumed,
      show Fold.letter j+2+(37+156)=Fold.letter (j+1) by unfold Fold.letter;omega,focus]
    apply congrArg (run _ _)
    unfold Fold.address;omega
  rw [c] at g
  exact g

theorem opposite (h : pending x n j (true::u) 0) :
    Posted x n (j+1) u true ∧ Posted (prior x n j) n (j+1) u false := by
  have o : Posted x n j ([true]++u) false := ⟨0,h,rfl,rfl⟩
  exact ⟨o.skip,0,h.delete,rfl,rfl⟩

theorem effect (h : pending x n j (true::u++a::v) 0) :
    let i := j+1+u.length
    sample (focus x n i)=shown a (!Fold.parity u) ∧
    sample (focus (prior x n j) n i)=shown a (Fold.parity u) := by
  obtain ⟨d,e⟩ := opposite (u:=u++a::v) h
  exact ⟨by simpa using d.skip.read,by simpa using e.skip.read⟩

theorem switch (h : pending x n j (true::u) 0) (l : j+1+u.length=n) :
    (alarmBit.eventually x ↔ Fold.parity u=true) ∧
    (alarmBit.eventually (edited x n j) ↔ Fold.parity u=false) := by
  obtain ⟨d,e⟩ := opposite h
  refine ⟨by simpa using (Shell.verdict (d.endAt l)).1,?_⟩
  have a : Shell.At (prior x n j) (Fold.endAt n) 0 (!Fold.parity u) := by simpa using e.endAt l
  have r := Fold.response (t:=Fold.letter j+2) a (by unfold Fold.letter Fold.endAt;omega)
  rw [agrees] at r
  cases g : Fold.parity u
  · exact iff_of_true ⟨_,(r.1 (by rw [g];rfl)).2.1⟩ rfl
  exact iff_of_false (r.2 (by rw [g];rfl)).2.1 (by decide)

end Rule30.TrackRibbon
