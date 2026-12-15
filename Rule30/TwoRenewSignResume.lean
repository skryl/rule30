import Rule30.TwoRenewSignAlarm

/-!
After an edit, the same receiver remains correct if the arriving
left side is intact. Positions in the public statements refer to
physical sites in the installed row.
-/
namespace Rule30.Two.Renewal.Sign.Query
open Feedback.Five
open Recurrent (translate toggle)
open Routing.Op (LeftEq)

def pin (q : Query) (n k u : Nat) (p : Int) :=
  toggle (run (q.seed n k) u) (offset k+p)
def edit (q : Query) (n k u : Nat) (p : Int) :=
  toggle (run (q.board n k) u) (q.place k+p)

theorem single (q : Query) (n k u : Nat) (p j : Int) :
    q.edit n k u p j≠run (q.board n k) u j ↔ j=q.place k+p :=
  Recurrent.toggle_one _ _ _

theorem shiftedEdit (q : Query) (n k u : Nat) (p : Int) :
    q.edit n k u p=Receiver.board (q.elapsed k) adapter (q.pin n k u p) := by
  funext i
  let z := 6*(q.size k:Int)
  have e : q.board n k=fun j => q.seed n k (j-z) := rfl
  change toggle (run (q.board n k) u) _ i=q.pin n k u p (i-z)
  rw [toggle,e,translate,pin,toggle]
  have b : i=q.place k+p ↔ i-z=offset k+p := by unfold place z;omega
  simp only [b]

theorem resumed (q : Query) (n k u : Nat) (p : Int) (l : n/2<4^k)
    (h : u≤q.elapsed k) (a : -(u:Int)≤offset k+p)
    (v : Receiver.Ready (run (q.pin n k u p) (q.elapsed k-u)) (q.elapsed k) adapter)
    (t : Nat) :
    detector.fires (run (q.edit n k u p) t) ↔ u+t=q.date k ∧
      run (q.pin n k u p) (q.elapsed k-u) (Receiver.site (q.elapsed k))=true := by
  let r := Receiver.rounds (q.elapsed k)
  have b : q.elapsed k≤13*r := by unfold r Receiver.rounds Receiver.chunks;omega
  have f := Receiver.transfer v
  have z : Handoff.arrival r (q.elapsed k) (run (q.pin n k u p) (q.elapsed k-u))=
      Handoff.arrival r u (q.pin n k u p) := by
    funext i
    rw [Handoff.arrival,Handoff.arrival,←run_add,
      show q.elapsed k-u+(13*r-q.elapsed k)=13*r-u by omega]
  dsimp only [r] at z
  rw [z] at f
  have e (i : Int) (d : i< -(u:Int)) : q.pin n k u p i=run (q.seed n k) u i :=
    if_neg (by omega)
  rw [shiftedEdit,Receiver.board,Handoff.resumed
    (Handoff.guarded (Receiver.live (q.contact n k l).1)) (Nat.le_trans h b) e f t,accepts]
  rfl

theorem focus (q : Query) (n k u : Nat) (p : Int) :
    q.pin n k u p = fun j =>
      toggle (run (q.initial n k (q.target k)) u) p (j-offset k) := by
  funext j
  unfold pin seed
  rw [toggle,toggle,translate]
  simp only [show j=offset k+p ↔ j-offset k=p by omega]

theorem resume (q : Query) (n k u : Nat) (p : Int) (l : n/2<4^k)
    (h : u≤q.elapsed k) (a : -(u:Int)≤offset k+p) {w : Row}
    (v : ∀ j, run (toggle (run (q.initial n k (q.target k)) u) p) (q.elapsed k-u)
      (j-q.distance k)=w j)
    (r : LeftEq w (q.target k)) (t : Nat) :
    detector.fires (run (q.edit n k u p) t) ↔ u+t=q.date k ∧ w 0=true := by
  have e : Receiver.focus (q.elapsed k) (run (q.pin n k u p) (q.elapsed k-u))=w := by
    funext j
    rw [Receiver.focus,focus,translate,coordinate,
      show j+(offset k-q.distance k)-offset k=j-q.distance k by omega,v]
  have c : Receiver.Ready (run (q.pin n k u p) (q.elapsed k-u)) (q.elapsed k) adapter := by
    rw [Receiver.Ready,e];exact r
  have s := congrFun e 0
  rw [Receiver.focus,Int.zero_add] at s
  rw [q.resumed n k u p l h a c t,s]

end Rule30.Two.Renewal.Sign.Query
