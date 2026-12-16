import Rule30.PentaSpliceBellMount
import Rule30.FlareTidepoolFilm

/-! Diagnostic schedules apply one optional single-site intervention
per operation. Toggling a generated command has exactly the effect
of interchanging OR and NOR for the state update. -/
namespace Rule30.Penta.Splice.Bell
open Rule30.Two.Feedback.Five (Held packet)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (adjust intervene Film Free restarted)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
set_option Elab.async false
variable {x y : Row} {a : Int} {k n : Nat} {p b d : Bool} {u v : Program}

theorem command (h : readyIn (focus x a) p b d y) :
    x (a-1)=b ∧ x (a+7)=d ∧
    run x 13 (a-4)=(b || d) ∧ run x 13 (a-17)=p := by
  obtain ⟨g,r⟩ := Splice.pins h
  obtain ⟨j,w,_⟩ := causal h
  rw [focus] at g r
  rw [translate] at j w
  rw [show a-1= -1+a by omega,show a+7=7+a by omega,
    show a-4= -4+a by omega,show a-17= -17+a by omega]
  exact ⟨g,r,j,w⟩

theorem crossed (h : readyIn (focus x a) p b d y) (e : Bool) :
    Held (focus (run (adjust x 13 (a-4) e) 52) (a-27)) y (state (op (p ^^ e) b d)) := by
  let c := (b || d) ^^ e
  have r : edit (focus x a) c=focus (adjust x 13 (a-4) e) a := by
    funext j
    rw [edit,translate,focus]
    by_cases q : j= -4
    · rw [if_pos q,show j+a=a-4 by omega]
      cases e
      · rw [show adjust x 13 (a-4) false=run x 13 by rfl,(command h).2.2.1]
        exact Bool.xor_false _
      rw [adjust,if_pos rfl,veto,if_pos rfl,(command h).2.2.1]
      exact Bool.xor_true _
    rw [if_neg q]
    cases e
    · rfl
    rw [adjust,if_pos rfl,veto,if_neg (by omega)]
  have q := accept h c
  rw [identify,r] at q
  unfold Recurrent.frame at q
  simp only [Recurrent.translate,translate] at q
  have eq : result p c=op (p ^^ e) b d := by
    unfold c
    cases p <;> cases b <;> cases d <;> cases e <;> decide
  rw [eq] at q
  rw [show focus (run (adjust x 13 (a-4) e) 52) (a-27)=
      (fun j => run (adjust x 13 (a-4) e) (13*4) (j-6*↑(4:Nat)-3+a)) by
    funext j;rw [focus];congr 1;omega]
  exact q

abbrev Schedule := Nat → Bool
def off : Schedule := fun _ => false
def tune (f : Schedule) (u : Program) : Program := u.mapIdx fun i z => (z.1 ^^ f i,z.2)
def date (k : Nat) := 65*k+13
def wire (n k : Nat) := center n k-4

def history (x : Row) (n : Nat) (f : Schedule) : Nat → Film
  | 0 => run x
  | k+1 => intervene (history x n f k) (date k) (wire n k) (f k)

theorem settled (x : Row) (n : Nat) (f : Schedule) (k : Nat) :
    Free (history x n f k) (65*k) := by
  cases k
  · exact Free.initial x
  next k =>
    rw [show 65*(k+1)=date k+52 by unfold date;omega,history]
    exact restarted _ _ _ _ _

theorem quiet (x : Row) (n k : Nat) : history x n off k=run x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [history,show off k=false by rfl,date,(settled x n off k).off 13 _,ih]

theorem ordinary (u : Program) : tune off u=u := by
  unfold tune
  induction u with
  | nil => rfl
  | cons z u ih =>
    obtain ⟨p,b⟩ := z
    simp [List.mapIdx_cons,off] at ih ⊢
    exact ih

theorem combine (u v : Program) (d : Bool) :
    stateAt (u++v) d=stateAt v (stateAt u d) := by
  induction u generalizing d with
  | nil => rfl
  | cons z u ih => obtain ⟨p,b⟩ := z;rw [List.cons_append,stateAt,stateAt,ih]

theorem tuneLast (f : Schedule) (u : Program) (p b d : Bool) :
    stateAt (tune f (u++[(p,b)])) d=op (p ^^ f u.length) b (stateAt (tune f u) d) := by
  rw [tune,List.mapIdx_append,combine]
  simp [tune,stateAt]

end Rule30.Penta.Splice.Bell
