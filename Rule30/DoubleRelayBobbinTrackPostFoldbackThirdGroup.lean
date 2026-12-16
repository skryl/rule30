import Rule30.DoubleRelayBobbinTrackPostFoldbackThirdPath
import Rule30.DoubleRelayBobbinTrackPostFoldbackBound

/-! Extract the signed traversal from actual Rule 30 predecessors.
The top layer compares one-period translates. The bottom layer
compares two-period translates on each of the two branches. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Foldback.Third
open HiddenTile.Birch (Exterior)
open Seam (whole back scale)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 1800

def group (x : Row) (p : Nat) (j : Int) : Group :=
  ⟨cell (Rule30.step (Rule30.step x)) (j+1),
   cell (Rule30.step (Rule30.step x)) (j+1-↑p),
   cell (Rule30.step x) j,cell (Rule30.step x) (j-↑p),
   compareAt x (2*p) (j-1),compareAt x (2*p) (j-1-↑p)⟩

variable {x : Row} {a p : Nat} {j : Int}

theorem sound (h : Exterior (Rule30.step (Rule30.step (Rule30.step x))) a p)
    (w : Exterior (Rule30.step x) a (2*p))
    (d : ¬Tail (Rule30.step (Rule30.step x)) p) (e : ¬Tail x (2*p)) (l : j+1< -↑a) :
    valid (group x p j) :=
  ⟨varies h d l,varies w e (j:=j-1) (by omega),varies w e (j:=j-1-(p:Int)) (by omega)⟩

theorem progress (h : Exterior (Rule30.step (Rule30.step (Rule30.step x))) a p)
    (w : Exterior (Rule30.step x) a (2*p)) (l : j+1< -↑a) :
    group x p (j-1)=west (Rule30.step (Rule30.step (Rule30.step x)) (j+1)) (group x p j) := by
  let u := Rule30.step x
  let z := Rule30.step u
  let b := Rule30.step z (j+1)
  have c : cell z j=prev b (cell z (j+1)) := by
    rw [←earlier,show j+1-1=j by omega]
  have d : cell z (j-↑p)=prev b (cell z (j+1-↑p)) := by
    rw [show j-↑p=j+1-↑p-1 by omega,earlier,whole h _ l]
  have e : cell u (j-1)=prev (cell z j).1 (cell u j) := earlier _ _
  have f : cell u (j-1-↑p)=prev (cell z (j-↑p)).1 (cell u (j-↑p)) := by
    rw [show j-1-↑p=j-↑p-1 by omega,earlier]
    rfl
  have g : compareAt x (2*p) (j-1-1)=change (cell u (j-1)).1 (compareAt x (2*p) (j-1)) :=
    changed w (by omega)
  have i : compareAt x (2*p) (j-1-1-↑p)=change (cell u (j-1-↑p)).1
      (compareAt x (2*p) (j-1-↑p)) := by
    rw [show j-1-1-↑p=j-1-↑p-1 by omega]
    exact changed w (by omega)
  rw [group,show j-1+1=j by omega,g,i,e,f,c,d]
  rfl

theorem adjacent (h : Exterior x a p) (l : j+1< -↑a) :
    cell x (j-↑p)=cell x j := by
  rw [cell,cell,show j-↑p+1=j+1-↑p by omega,whole h _ (by omega),whole h _ l]

theorem reverse (u v : Pair) : shape u v=shape v u := by
  obtain ⟨a,b⟩ := u
  obtain ⟨c,d⟩ := v
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem exchange (z : Exterior (Rule30.step (Rule30.step x)) a (2*p))
    (w : Exterior (Rule30.step x) a (2*p)) (r : Exterior x a (2*(2*p)))
    (l : j+2< -↑a) : group x p (j-↑p)=swap (group x p j) := by
  simp only [group,swap,compareAt]
  rw [show j-↑p+1=j+1-↑p by omega,show j-↑p-1=j-1-↑p by omega,
    show j+1-↑p-↑p=j+1-↑(2*p:Nat) by omega,show j-↑p-↑p=j-↑(2*p:Nat) by omega,
    show j-1-↑p-↑p=j-1-↑(2*p:Nat) by omega,
    show j-1-↑(2*p:Nat)-↑(2*p:Nat)=j-1-↑(2*(2*p):Nat) by omega,
    adjacent z (by omega),adjacent w (by omega),adjacent r (by omega),
    reverse (cell x (j-1-↑(2*p:Nat)))]

end Rule30.DoubleRelay.Bobbin.Track.Post.Foldback.Third
