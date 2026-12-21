import Rule30.BobbinLogicReturnCyclerTwinCanon

/-! The shared regenerative prefix is mandatory even at the stopped
phase, whose marker displays a high. This requirement applies to
each passing certificate, with no hypothesis on its programmed moves. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Action (act below)
open Turing
set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000

def Stop (r : Digit) (f g : Tape) :=
  act f (beginAt true r)=endAt true r ∧ agrees (below f (beginAt true r)) g

theorem keep {r : Digit} (e : Legal r) :
    act [0] (beginAt true r)=beginAt true r ∧ below [0] (beginAt true r)=[0] := by
  have h := retained (first true r) e
  have b : marker r (first true r)=4::(marker r (first true r)).tail := by
    rw [startMarker]
    rfl
  rw [Drift.Sends,b,act,below] at h
  have j : below [0] (marker r (first true r)).tail=[2] := h.2
  have i : act [0] (marker r (first true r)).tail=(marker r (first true r)).tail :=
    (List.cons.inj h.1).2
  rw [beginAt,Action.extend,Action.below.append,j,i]
  exact ⟨rfl,rfl⟩

theorem stopShort (k : Fin 8) :
    act (root.take k.val) (beginAt true 0)≠endAt true 0 := by
  rw [Ne,←observes.iff]
  decide +revert +kernel

theorem stopRestrict (d : Digit) :
    below [d] (beginAt true 0).tail=root ∨
    (below [4+d] (beginAt true 2).tail).head?=some 0 := by
  rw [←result.eq,←result.eq]
  decide +revert +kernel

variable {r : Digit} {f g : Tape}

theorem Stop.strip (e : Legal r) (t : Stop r (0::f) (0::g)) : Stop r f g := by
  obtain ⟨i,j⟩ := keep e
  obtain ⟨a,x,y,b⟩ := t
  change act ([0]++f) _=_ at a
  change below ([0]++f) _ ++ _=_ at b
  rw [Action.append,i] at a
  rw [Action.below.product,i,j,List.cons_append] at b
  exact ⟨a,x,y,(List.cons.inj b).2⟩

theorem stopProduced (p : Stop 0 f g) : (send 0 f).ones≠[] := by
  intro v
  have a := congrArg List.tail p.1
  rw [show beginAt true 0=0::(beginAt true 0).tail from rfl,act,List.tail_cons,
    v,Action.none] at a
  exact (show (beginAt true 0).tail≠(endAt true 0).tail by decide) a

theorem stopForce {b : Digit} {w : Tape}
    (p : Stop 0 f (b::w)) (q : Stop 2 f (b::w)) (e : b≠0) : agrees root (b::w) := by
  obtain ⟨d,v,j⟩ := List.exists_cons_of_ne_nil (stopProduced p)
  rcases stopRestrict d with h|h
  · obtain ⟨a,u,z⟩ := p.2
    rw [show beginAt true 0=0::(beginAt true 0).tail from rfl,below,j,
      show d::v=[d]++v from rfl,Action.below.product,h,List.append_assoc] at z
    exact ⟨_,_,z⟩
  · obtain ⟨a,u,z⟩ := q.2
    have k : (send 4 f).ones=(4+d)::Normal.move 4 v := by
      change Branch.sec f 4=_
      rw [Normal.uniform,show Branch.sec f 0=d::v from j]
      rfl
    rw [show beginAt true 2=4::(beginAt true 2).tail from rfl,below,k,
      show (4+d)::Normal.move 4 v=[4+d]++Normal.move 4 v from rfl,
      Action.below.product,List.append_assoc] at z
    exact (mismatch e h z).elim

theorem stopProper (h : Stop 0 f g) (z : agrees root f) :
    ∃u, f=root++u ∧ u≠[] := by
  obtain ⟨a,b,c⟩ := z
  have j : ∀s, root≠f++s := by
    intro s e
    have l : f.length<8 := by
      have y : root.length=7 := rfl
      rw [e,List.length_append] at y
      omega
    have t := stopShort ⟨f.length,l⟩
    dsimp only at t
    rw [e,List.take_left] at t
    exact t h.1
  rcases List.append_eq_append_iff.mp c with ⟨u,e,_⟩ | ⟨u,e,_⟩
  · refine ⟨u,e,?_⟩
    intro v
    rw [v,List.append_nil] at e
    exact j [] (by rw [List.append_nil,e])
  · exact (j u e).elim

open Reel (ticks)

theorem stopPair (p : Stop 0 f g) (q : Stop 2 f g) (v : Lane false 0 g f) :
    ∃ k u w, f=ticks 0 k++root++u ∧ g=ticks 0 k++root++w ∧ u≠[] ∧ w≠[] := by
  induction f generalizing g with
  | nil => exact (stopShort 0 p.1).elim
  | cons a f ih =>
    cases g with
    | nil => exact (short false 0 v.1).elim
    | cons b g =>
      by_cases e : b=0
      · subst b
        have t := mustStart (by decide) v
        subst a
        obtain ⟨k,u,w,i,j,d⟩ := ih (p.strip (by decide)) (q.strip (by decide))
          (strip (by decide) v)
        refine ⟨k+1,u,w,?_,?_,d⟩
        · rw [i];rfl
        · rw [j];rfl
      · obtain ⟨w,j,z⟩ := proper v.1 (stopForce p q e)
        obtain ⟨x,y,k⟩ := v.2
        rw [j,Action.below.product,returned false (by unfold Low;decide),List.append_assoc] at k
        obtain ⟨u,i,t⟩ := stopProper p ⟨_,_,k⟩
        exact ⟨0,u,w,i,j,t,z⟩

def stopObligation (r : Digit) (u : Tape) :=
  act u (act root (beginAt true r))=endAt true r

theorem stopTail {k : Nat} {u : Tape} (e : Legal r)
    (v : Stop r (ticks 0 k++root++u) g) : stopObligation r u := by
  have z : Drift.Sends (beginAt true r) [0] (beginAt true r) [0] := keep e
  have h := v.1
  rw [Action.append,Action.append,ticks,(Scale.copies z k).1] at h
  exact h

theorem mandatory {σ : Type} {p : Table σ} {u : Phase (Option σ) → Control}
    (h : passes p u) :
    let f := profile (u (.head none false))
    let g := profile (u (.take none))
    ∃ k a b, f=ticks 0 k++root++a ∧ g=ticks 0 k++root++b ∧
      stopObligation 0 a ∧ stopObligation 2 a ∧
      obligation false 0 b ∧ obligation false 1 b := by
  let f := u (.head none false)
  let g := u (.take none)
  have z : Check false (mode false 0) 0 g f := h.1.2.2 0
  have t : Check false (mode false 1) 1 g f := h.1.2.2 1
  have i (r : Fin 3) : Stop ⟨r.val,by omega⟩ (profile f) (profile g) := by
    let d : Digit := ⟨r.val,by omega⟩
    have c : Check true (first true d) d f g := h.1.1 false r
    obtain ⟨a,b⟩ := pushCut c (show 0<625 by decide) (point z.1)
    obtain ⟨x,y,e⟩ := b
    exact ⟨a,_,_,e⟩
  obtain ⟨k,a,b,x,y,_,_⟩ := stopPair (i 0) (i 2) (necessary z (by decide))
  refine ⟨k,a,b,x,y,?_,?_,?_,?_⟩
  · apply stopTail (g:=profile g) (k:=k) (by decide)
    rw [←x]
    exact i 0
  · apply stopTail (g:=profile g) (k:=k) (by decide)
    rw [←x]
    exact i 2
  · apply tail (w:=profile f) (k:=k) (by decide)
    rw [←y]
    exact necessary z (by decide)
  · apply tail (w:=profile f) (k:=k) (by decide)
    rw [←y]
    exact necessary t (by decide)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
