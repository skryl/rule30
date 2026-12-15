import Rule30.TwoFeedbackFiveWire

/-!
At any slot, one physical site supplies the Boolean instruction.
Invert it once. The same alarm at the same absolute date now
answers the word with that instruction complemented.
-/
namespace Rule30.Two.Feedback.Five
open Recurrent Recurrent.Line Routing.Op Wall

def site (v : List Bool) (d : Nat) : Int := 6*↑(turns (v.length+1)+d)-1

private theorem output {r : Row} {w : List Bool} {s : State} {d : Nat}
    (a : Live r w (Seal.tape (Line.clock d stripe)) s) (h : d%8=0)
    (t : Nat) (k : 13*turns w.length≤t) :
    detector.fires (run (place r (turns w.length+d)) t) ↔
      t=13*(turns w.length+d)+4 ∧ eval w s=0 := by
  have z := Seal.transfer a.finish
  rw [← frame_add,← turns] at z
  by_cases e : t<13*(turns w.length+d)
  · have j : run (place r (turns w.length+d)) (13*turns w.length)=
        place (frame r (turns w.length)) d := by
      funext i
      unfold place frame
      rw [translate]
      congr 1
      omega
    rw [show t=13*turns w.length+(t-13*turns w.length) by omega,run_add,j]
    exact iff_of_false (aligned z.base (by omega)) (by omega)
  have b := z.skip
  have g : ∀ s, Recurrent.advance s d=s := by
    intro s
    apply Fin.ext
    change (s.val+d)%8=_
    omega
  rw [g,← frame_add] at b
  have j : run (place r (turns w.length+d)) (13*(turns w.length+d))=
      frame r (turns w.length+d) := by
    funext i
    unfold place frame
    rw [translate]
  rw [show t=13*(turns w.length+d)+(t-13*(turns w.length+d)) by omega,run_add,j,exact_time b]
  exact and_congr (by omega) (by simp)

theorem probe (u : List Bool) (b : Bool) (v : List Bool) (s : State) :
    let w := u++b::v
    let r := run (board w s) (39*u.length)
    let j := site v (delay w.length)
    r j=b ∧ ∀ t, detector.fires (run (toggle r j) t) ↔
      39*u.length+t=date w.length ∧ eval (u++(!b)::v) s=0 := by
  let w := u++b::v
  let d := delay w.length
  let x := seed w d s
  let y := frame x (3*u.length)
  let j := site v d
  let r := run (board w s) (39*u.length)
  have a : Live x (u++b::v) (Seal.tape (Line.clock d stripe)) s := start _ _ _
  have c : Live y (b::v) (Seal.tape (Line.clock d stripe)) (eval u s) := a.execute
  have q : turns w.length=3*u.length+turns (v.length+1) := by
    simp only [w,List.length_append,List.length_cons,turns]
    omega
  have loc (i : Int) : r i=y (i-6*↑(turns (v.length+1)+d)) := by
    change run (place x (turns w.length+d)) _ _=frame x (3*u.length) _
    unfold place frame
    rw [translate]
    congr 1 <;> omega
  change r j=b ∧ ∀ t, detector.fires (run (toggle r j) t) ↔ _
  refine ⟨?_,?_⟩
  · rw [loc,show j-6*↑(turns (v.length+1)+d)= -1 by unfold j site;omega,c.command]
  intro t
  by_cases k : 39*u.length+t≤13*turns w.length
  · have eq : toggle r j=place (toggle (run x (39*u.length)) (-18*u.length-1))
        (turns w.length+d) := by
      funext i
      change toggle (run (place x (turns w.length+d)) _) j i=_
      unfold toggle place
      rw [translate]
      unfold j site
      dsimp only
      split <;> split <;> first | rfl | omega
    rw [eq]
    have e := guarded w
    have base : LeftEq x (strip w (delay w.length)) := a.base
    refine iff_of_false ?_ ?_
    · by_cases z : u=[]
      · subst u
        have l := a.reverse
        change ¬detector.fires (run (place (toggle x (-1))
          (turns ((!b)::v).length+delay ((!b)::v).length)) t)
        exact (guarded ((!b)::v)).silent l.base (by simpa [w] using k)
      have n : 0<u.length := by cases u with | nil => contradiction | cons i u => simp
      apply e.edited base (m:=39*u.length) k
      intro i hi
      exact if_neg (by omega : i≠ -18*u.length-1)
    unfold date
    change ¬(39*u.length+t=13*(turns w.length+d)+4 ∧ _)
    omega
  have eq : toggle r j=place (toggle y (-1)) (turns (v.length+1)+d) := by
    funext i
    unfold toggle place
    rw [loc]
    unfold j site
    dsimp only
    split <;> split <;> first | rfl | omega
  have g := output c.reverse (by unfold d delay;omega) t (by rw [List.length_cons];omega)
  rw [List.length_cons] at g
  rw [eq,g,compose,eval]
  refine and_congr ?_ Iff.rfl
  change t=13*(turns (v.length+1)+d)+4 ↔ 39*u.length+t=13*(turns w.length+d)+4
  omega

end Rule30.Two.Feedback.Five
