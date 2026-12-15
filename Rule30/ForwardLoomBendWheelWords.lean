import Rule30.ForwardLoomBendWheelPatch

/-! Put the two input bits before a finite mask word. The appended
item at each turn is the head XOR its instruction bit. The next
child sees the waiting bit. The child after that sees the new item.
The final rotation lets even the last item reach a child. -/
namespace Rule30.ForwardLoom.Bend.Wheel.Stop
open HiddenTile
open HiddenTile.Willow (Slot pair newer older)
open HiddenTile.Twig (Feed Rules state)

variable {x : Row} {r : Rules} {n m k : Nat} {i : Slot}

theorem Script.action (g : Script x (push r) n m i) (l : k<m) :
    head x (k+1)=waiting x k ∧ arrive x k 16863=waiting x k ∧
    fresh x k=r (n+k) (child x k) (waiting x k) ∧ waiting x (k+1)=fresh x k := by
  rw [(g.raw k (by omega)).2,(g.stored k (by omega)).1,(g.stored k (by omega)).2,
    (g.stored (k+1) l).1,(g.stored (k+1) l).2,(g.received k l).1,(g.received k l).2,
    state,push,pair.left,pair.right]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Script.children (g : Script x (push r) n m i) (l : k+2≤m) :
    child x (k+1)=waiting x k ∧ child x (k+2)=fresh x k := by
  rw [(g.raw _ (by omega)).2,(g.raw _ l).2,
    (g.action (k:=k) (by omega)).1,(g.action (k:=k+1) l).1,(g.action (k:=k) (by omega)).2.2.2]
  exact ⟨rfl,rfl⟩

theorem Script.intervene (g : Script x (push r) n m i) (l : k+2≤m) (v : Bool) :
    let z := run (write x k v) 11
    child z 0=waiting x k ∧ child z 1=v := by
  have h := g.changed k (by omega) v
  rw [state,push,pair.left,←(g.stored k (by omega)).2] at h
  dsimp only
  rw [(h.raw 0 (by omega)).2,(h.stored 0 (by omega)).1,state,pair.left,
      (h.raw 1 (by omega)).2,(h.action (k:=0) (by omega)).1,
      (h.stored 0 (by omega)).2,state,pair.right]
  exact ⟨rfl,rfl⟩

def jobs (u : List Bool) : Job :=
  ⟨push (mix (fromWord (u.drop 2))), (u.drop 2).length+1,Twig.input u⟩

def xorCode := compiler jobs
def installed (q b : Bool) (w : List Bool) := xorCode.row (q::b::w)

variable (q b : Bool) (w : List Bool)

theorem starts :
    Script (installed q b w) (push (mix (fromWord w))) 0 (w.length+1) (pair q b) :=
  compiler.starts jobs (q::b::w)

theorem initial :
    head (installed q b w) 0=q ∧ waiting (installed q b w) 0=b := by
  have h := (starts q b w).stored 0 (by omega)
  rwa [state,pair.left,pair.right] at h

theorem instructions (k : Nat) (l : k<w.length) :
    let y := installed q b w
    fresh y k=(child y k ^^ w[k]) ∧
    child y (k+1)=waiting y k ∧ child y (k+2)=fresh y k ∧
    ∀v,let z := run (write y k v) 11;child z 0=waiting y k ∧ child z 1=v := by
  have h := starts q b w
  have c := h.children (k:=k) (by omega)
  refine ⟨?_,c.1,c.2,h.intervene (by omega)⟩
  rw [(h.action (k:=k) (by omega)).2.2.1,mix,Nat.zero_add,fromWord,List.getElem?_eq_getElem l]
  rfl

theorem wordResult (t : Nat) :
    let y := installed q b w
    alarm (run y) t ↔ t=period*w.length+24616 ∧
      head y w.length=false ∧ waiting y w.length=false := by
  have h := starts q b w
  dsimp only
  rw [h.report,(h.stored w.length (by omega)).1,(h.stored w.length (by omega)).2]
  exact and_congr_right fun _ =>
    (by decide : ∀i : Slot,i=0 ↔ older i=false ∧ newer i=false) _

theorem shared (q' b' : Bool) (j : Int) (l : j<16856) :
    installed q b w j=installed q' b' w j := by
  rw [installed,installed,xorCode,compiler.same _ _ _ (by omega),compiler.same _ _ _ (by omega)]
  exact Job.common (jobs (q::b::w)) (jobs (q'::b'::w)) rfl rfl _ l

end Rule30.ForwardLoom.Bend.Wheel.Stop
