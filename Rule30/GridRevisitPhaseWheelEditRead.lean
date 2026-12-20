import Rule30.GridRevisitPhaseWheelEditCheck

/-!
A fixed neighboring high bit controls whether the one-cell diagnostic
has a persistent effect. Open eastern suffixes on the edited cases are
certified separately from the unedited instructions.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel.Edit
open HiddenFollow.Phase (Bridge.Arrival Border eff cleared)
open HiddenTile (Strip)
open HiddenTile.Fir (view)
open HiddenTile.Cascade (set)
open Ruler (frame)
open Packet (Has evolve)

variable {x y : Row} {j : Int} {i : Fin 4} {t p : Nat}

def flip (x : Row) (j : Int) := set x j (!x j)
def changed (x : Row) (j : Int) := flip (run x 117) (j-3)

theorem read (a : Edge x j .a i) (u : Strip x (j-1194) 1194 (plate .first)) :
    Strip (run x 117) (j-1077) (width i) (pivot i) := by
  let n := Lane.a.offset i
  let s := Lane.a.state i
  have l : n≤117 := (by decide : ∀i,Lane.a.offset i≤117) i
  have v := verified .first i
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at v
  have w := (layers v.1.1 a.1 u).1
  have f : Has (view (frame x n) (j-1194)) 0 1194 (layer .first (plate .first) n) := by
    intro k b
    rw [view,Int.zero_add]
    exact (w k b).symm
  have g : Has (view (frame x n) (j-1194)) (0+↑(1194:Nat)) s.width s.code := by
    intro k b
    rw [view,show j-1194+(0+↑(1194:Nat)+↑k)=j+↑k by omega]
    exact (a.2.1 k b).symm
  have d := seen i
  simp only [before,Bool.and_eq_true] at d
  have z := ((TagRelay.Sixteen.Ending.begin (f.append g)).advance d.1).1
  rw [HiddenFollow.Phase.Tap.plane,←Ruler.add,show n+(117-Lane.a.offset i)=117 by
    unfold n at *;omega] at z
  intro k b
  have e := z k b
  rw [view,frame,show j-1194+(0+↑k)+↑(117:Nat)=j-1077+↑k by omega] at e
  exact e.symm

theorem visible (h : Strip x (j-1077) (width i) (pivot i)) :
    x (j-3)=(!i.val.testBit 0) ∧ x (j-2)=i.val.testBit 1 := by
  have d := seen i
  simp only [before,Bool.and_eq_true,decide_eq_true_eq] at d
  obtain ⟨l,b,c⟩ := d.2
  rw [show j-3=j-1077+↑(1074:Nat) by omega,show j-2=j-1077+↑(1075:Nat) by omega,
    h _ (by omega),h _ l,b,c]
  exact ⟨rfl,rfl⟩

theorem write (h : Strip x (j-1077) (width i) (pivot i)) :
    Strip (flip x (j-3)) (j-1077) (width i) (edited i (pivot i)) := by
  rw [flip,(visible h).1,Bool.not_not,show j-3=j-1077+↑(1074:Nat) by omega]
  exact HiddenTile.Cascade.edit h _ _

theorem onward (h : Strip x j (width i) (edited i (pivot i))) :
    HiddenFollow.Phase.Bridge.Arrival x j 160 (Lane.b.state (port i)) (elapsed i) := by
  have f : Has (view x j) 0 (width i) (edited i (pivot i)) := by
    intro k b
    rw [view,Int.zero_add]
    exact (h k b).symm
  have g := flipped i
  simp only [after,Bool.and_eq_true] at g
  obtain ⟨a,b⟩ := (TagRelay.Sixteen.Ending.begin f).advance g.2
  rw [HiddenFollow.Phase.Tap.plane] at a
  refine ⟨?_,?_,(by decide : ∀i,(160+elapsed i)%34=(Lane.b.state (port i)).phase%34) i⟩
  · intro k l
    refine ⟨evolve (edited i (pivot i)) k,?_,cleared g.1 l⟩
    intro r u
    have w := b k l r u
    rw [HiddenFollow.Phase.Tap.plane] at w
    exact w
  intro r u
  have w := a r u
  rw [Int.zero_add] at w
  exact w.symm

theorem same (a : Border x j p) (b : Border y j p) :
    x j=y j ∧ (x j || x (j+1))=(y j || y (j+1)) := by
  obtain ⟨v,r,e⟩ := a.small
  obtain ⟨w,s,l⟩ := b.small
  have f := r 0 (by decide)
  have g := r 1 (by decide)
  have u := s 0 (by decide)
  have k := s 1 (by decide)
  simp only [Int.natCast_zero,Int.add_zero,Int.natCast_one] at f g u k
  rw [f,g,u,k]
  exact (by decide : ∀v w : Fin 4,eff v.val=eff w.val →
    v.val.testBit 0=w.val.testBit 0 ∧ (v.val.testBit 0 || v.val.testBit 1)=
      (w.val.testBit 0 || w.val.testBit 1)) v w (e.trans l.symm)

theorem intact (h : ∀r,r<j → x r=y r)
    (a : ∀k,k<t → Border (frame x k) j (p+k))
    (b : ∀k,k<t → Border (frame y k) j (p+k)) :
    ∀r,r<j+↑t → run x t r=run y t r := by
  have g : ∀r,r<j → frame x t r=frame y t r := by
    induction t with
    | zero => simpa only [Ruler.origin] using h
    | succ t ih =>
      have w := ih (fun k l => a k (by omega)) (fun k l => b k (by omega))
      have e := same (a t (by omega)) (b t (by omega))
      intro r l
      rw [HiddenTile.advance,HiddenTile.advance,w r l,localRule,localRule]
      by_cases u : r+1=j
      · rw [show r+2=j+1 by omega,u,e.2]
      rw [w (r+1) (by omega)]
      by_cases u : r+2=j
      · rw [u,e.1]
      rw [w (r+2) (by omega)]
  intro r l
  have z := g (r-↑t) (by omega)
  rwa [frame,frame,Int.sub_add_cancel] at z

end Rule30.Grid.Revisit.PhaseCounter.Wheel.Edit
