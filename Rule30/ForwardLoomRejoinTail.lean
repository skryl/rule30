import Rule30.ForwardLoomRejoinWall

namespace Rule30.ForwardLoom.Rejoin
open Seam Watched.Control

def Wall (p : Rail) (a : Nat) := ∀i,p (i+a)=ground 0 i

variable {p : Rail} {a : Nat} (h : Wall p a)
include h

theorem Wall.one (t : 2≤a) (c d : Bool) :
    Wall (Probe.prepare (shove p true) c d) (31+a) := by
  intro i
  rw [←Nat.add_assoc]
  cases c
  · cases d
    · exact two h false true i
    rw [both]
    have h' : Wall (patch p) a := by
      intro j
      obtain ⟨v,m⟩ : ∃v,j+a=v+2 := ⟨j+a-2,by omega⟩
      rw [m,patch,←m,h]
    exact two h' _ _ _
  rw [same]
  exact two h _ _ _

theorem Wall.extend (t : 2≤a) (w : Plan) :
    Wall (control w p) (31*w.length+a) := by
  induction w with
  | nil => simpa [control]
  | cons z w ih =>
    obtain ⟨c,d⟩ := z
    rw [control,List.length_cons,show 31*(w.length+1)+a=31+(31*w.length+a) by omega]
    exact ih.one (by omega) c d

theorem Wall.pre (v : Word) (e : v.length%2=0) :
    Wall (Recall.pre v p) (span v+a) := by
  match v with
  | [] => rw [show span []=0 by rfl,Nat.zero_add];exact h
  | [_] => simp at e
  | c::d::v =>
    have k := Wall.pre v (by simp at e;omega)
    intro i
    rw [show i+(span (c::d::v)+a)=i+31+(span v+a) by simp [span];omega]
    exact two k c d _
termination_by v.length

end Rule30.ForwardLoom.Rejoin
