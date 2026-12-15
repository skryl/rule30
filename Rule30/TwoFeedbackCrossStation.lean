import Rule30.TwoFeedbackCrossGuard

/-!
Full tape exhaustion, a fixed detector and one-site live-label
writes continue to work with the dense fourth command. The label
write is at the first ordinary letter of the selected block.
-/
namespace Rule30.Two.Feedback.Control.Cross
open Recurrent (frame)
open Wall (detector stripe)

def letter (q : Letter) : Symbol := ⟨q.val,by omega⟩
def embed (u : Word) : Program := u.map letter

theorem normal (q : Letter) : letter q≠3 ∧ old (letter q)=q := by decide +revert

theorem load_letter (q : Letter) (y : Row) : runOne (letter q) y=slot q y := by
  rw [runOne,if_neg (normal q).1,(normal q).2]

theorem act_letter (q : Letter) (l : Level) : apply (letter q) l=act q l := by
  rw [apply,if_neg (normal q).1,(normal q).2]

theorem old_time (q : Letter) : time (letter q)=1 := by rw [time,if_neg (normal q).1]

theorem embed_cost (u : Word) : cost (embed u)=u.length := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    change cost (letter q::embed u)=_
    rw [cost,old_time,ih,List.length_cons,Nat.add_comm]

theorem embed_eval (u : Word) (l : Level) : eval (embed u) l=Control.eval u l := by
  induction u generalizing l with
  | nil => rfl
  | cons q u ih =>
    change eval (letter q::embed u) l=_
    rw [eval,act_letter,ih,Control.eval]

def distance (w : Program) (d : Nat) := 42*cost w+d
def board (r : Row) (w : Program) (d : Nat) := Wall.place r (distance w d)

structure Ready (r : Row) (w : Program) (l : Level) (d : Nat) : Prop where
  ready : Live r w (Recurrent.Line.clock d stripe) l
  space : Clear w d

variable {r y : Row} {u w : Program} {q : Letter} {d : Nat} {l : Level}

theorem first (a : Live r (letter q::w) y l) : Holds r [q] (load w y) l := by
  unfold Live at a
  rw [load,load_letter] at a
  exact a

theorem Ready.visit (a : Ready r (u++w) l d) :
    Ready (frame r (42*cost u)) w (eval u l) d ∧
    run (board r (u++w) d) (546*cost u)=board (frame r (42*cost u)) w d := by
  refine ⟨⟨a.ready.execute,a.space.suffix⟩,?_⟩
  funext i
  unfold board Wall.place frame distance
  rw [Recurrent.translate,add]
  congr 1 <;> omega

theorem Ready.alarm (a : Ready r w l d) (k : low (eval w l)=false) (t : Nat) :
    detector.fires (run (board r w d) t) ↔ t=13*distance w d+4 ∧ eval w l=0 := by
  by_cases e : t<546*cost w
  · have p := a.space.guarded (by omega)
    exact iff_of_false (p.silent a.ready.base (by omega)) (by unfold distance;omega)
  have z : Ready r (w++[]) l d := by simpa
  have h := z.visit
  rw [List.append_nil] at h
  have p : Control.Live (frame r (42*cost w)) [] (eval w l) d :=
    ⟨h.1.ready,⟨a.space.phase,by simp,Or.inr rfl⟩⟩
  rw [show t=546*cost w+(t-546*cost w) by omega,run_add,h.2]
  have g : ∀ s, board s [] d=Control.board s [] d := by intro s;rfl
  rw [g,p.alarm k]
  exact and_congr (by unfold distance Control.distance;rw [List.length_nil];omega) Iff.rfl

theorem Ready.eventually (a : Ready r w l d) (k : low (eval w l)=false) :
    detector.eventually (board r w d) ↔ eval w l=0 := by
  simp only [Detector.eventually,a.alarm k,exists_eq_left]

theorem Ready.edited (a : Ready r (letter q::w) l d) (b : Bool)
    (f : low (eval (letter q::w) (Branch.set l b))=false) :
    detector.eventually (Branch.press (board r (letter q::w) d)
      (Branch.center (cost (letter q::w)) d) (some b)) ↔ eval (letter q::w) (Branch.set l b)=0 := by
  have k : Ready (Branch.resume r b) w (act q (Branch.set l b)) d :=
    ⟨Branch.feedback (first a.ready) b,a.space.next⟩
  have g : Branch.press (board r (letter q::w) d) (Branch.center (cost (letter q::w)) d) (some b)=
      board (Branch.edit r b) (letter q::w) d := by
    funext i
    unfold board Wall.place Branch.edit
    rw [Branch.press,Recurrent.toggle,Recurrent.toggle,Recurrent.translate]
    unfold Branch.center distance
    split <;> split <;> first | rfl | omega
  have t : run (board (Branch.edit r b) (letter q::w) d) (546-Branch.tick b)=
      board (Branch.resume r b) w d := by
    funext i
    unfold board Wall.place distance Branch.resume
    rw [cost,old_time,Recurrent.translate]
    congr 1
    omega
  rw [eval,act_letter] at f ⊢
  rw [g,← k.eventually f,← t]
  constructor
  · rintro ⟨i,j⟩
    have e : 546-Branch.tick b≤i := by
      apply Nat.le_of_not_gt
      intro z
      refine (a.space.guarded (by rw [cost,old_time];omega)).edited a.ready.base
        (m:=Branch.tick b) (by rw [cost,old_time];omega) ?_ j
      intro v h
      exact if_neg (by unfold Branch.site;split <;> omega : v≠Branch.site b)
    refine ⟨i-(546-Branch.tick b),?_⟩
    rw [← run_add,show 546-Branch.tick b+(i-(546-Branch.tick b))=i by omega]
    exact j
  rintro ⟨i,j⟩
  exact ⟨546-Branch.tick b+i,by rw [run_add];exact j⟩

end Rule30.Two.Feedback.Control.Cross
