import Rule30.PentaTwinShape

/-! The two rim cells return to the middle after each pair of
cycles. The new blank symbols keep both halves exactly equal. -/
namespace Rule30.Penta.Twin
set_option Elab.async false
open Counter (Program)
open Symbol
variable {Q : Type} {p : Program Q} {i : Code Q} {h : Nat} {z : Bool}
variable {u v : Lane} {a b : List Packet}

theorem first (hu : u.length+1=h) (hv : v.length+1=h)
    (x : Scan (controller p) true false (stems i false u) z (seeds i false a))
    (y : Scan (controller p) false z (stems i true v) false (seeds i true b)) :
    Plain (controller p) h (full i u v) (stage i z a b) := by
  have t : Scan (controller p) true z [rim i false] z
      [seed i false (.one none),answer i z] := .cons rfl rfl rfl (.nil _)
  refine ⟨start i u,finish i v,z,after i a ++ [answer i z],before i b,?_,?_,?_,?_,rfl,?_⟩
  · simpa [start,stems] using hu
  · simpa [finish,stems] using hv
  · rw [after,List.append_assoc]
    exact x.append t
  · exact .cons rfl rfl rfl y
  · exact List.append_assoc _ _ _

def leftLane (a : List Packet) := unpack false a ++ [none,none,none]
def rightLane (b : List Packet) := [none,none,none] ++ unpack true b

theorem second (p : Program Q) (i : Code Q) (z : Bool)
    (ha : a.length+2=2*h) (hb : b.length+2=2*h) :
    Global (controller p) h (stage i z a b)
      (full (dest p i z) (leftLane a) (rightLane b)) := by
  let j := dest p i z
  have post : Scan (controller p) false z (after i a) z
      (stems j false (unpack false a) ++ [stem j false none,stem j false none]) := by
    have e : Scan (controller p) false z [seed i false (.one none)] z
        [stem j false none,stem j false none] := .cons rfl rfl rfl (.nil _)
    exact (release p i false z a).append e
  have pre : Scan (controller p) true z (before i b) z (finish j (rightLane b)) := by
    exact .cons rfl rfl rfl (.cons rfl rfl rfl (release p i true z b))
  refine ⟨before i b,after i a,z,z,_,_,answer i z,?_,?_,pre,post,rfl,?_,rfl,?_⟩
  · simp [before,seeds];omega
  · simpa [after,seeds] using ha
  · simp [controller,ok]
  · simp only [full,start,leftLane,stems.append,List.append_assoc,controller,output]
    rfl

end Rule30.Penta.Twin
