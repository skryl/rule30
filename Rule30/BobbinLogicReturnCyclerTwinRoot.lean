import Rule30.BobbinLogicReturnCyclerTwinAnchor

/-!
A size-free necessary condition for a steady rightward writer.
On bottom and zero inputs the take phase returns to the same head.
A head pushing zero returns to the same take phase. The controllers
may share an arbitrary run of silent zeros. The next seven labels
are forced and regenerate literally.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Action (act below)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 22000
variable {f g x y : Tape} {left : Bool}

theorem proper (h : act f (path left 0)=required left 0)
    (z : agrees root f) : ∃u, f=root++u ∧ u≠[] := by
  obtain ⟨a,b,c⟩ := z
  have j : ∀s, root≠f++s := by
    intro s e
    have l : f.length<8 := by
      have q : root.length=7 := rfl
      rw [e,List.length_append] at q
      omega
    have t := short left ⟨f.length,l⟩
    dsimp only at t
    rw [e,List.take_left] at t
    exact t h
  rcases List.append_eq_append_iff.mp c with ⟨u,e,_⟩ | ⟨u,e,_⟩
  · refine ⟨u,e,?_⟩
    intro v
    rw [v,List.append_nil] at e
    exact j [] (by rw [List.append_nil,e])
  · exact (j u e).elim

theorem produced (h : act f (path true 0)=required true 0) :
    (send 0 f).ones≠[] := by
  intro v
  have z : path true 0=0::(path true 0).tail := rfl
  have a := congrArg List.tail h
  rw [z,act,List.tail_cons,v,Action.none] at a
  exact later true a

theorem mismatch {b : Digit} {w : Tape} (e : b≠0) (h : x.head?=some 0)
    (z : x++y=(b::w)++g) : False := by
  cases x with
  | nil => contradiction
  | cons i l => exact e (((List.cons.inj z).1.symm).trans (Option.some.inj h))

theorem force {b : Digit} {w : Tape} (p : Lane true 0 f (b::w))
    (q : Lane true 2 f (b::w)) (e : b≠0) : agrees root (b::w) := by
  obtain ⟨d,v,j⟩ := List.exists_cons_of_ne_nil (produced p.1)
  rcases restrict d with h|h
  · obtain ⟨a,u,z⟩ := p.2
    have y : full true 0=0::(full true 0).tail := rfl
    rw [y,below,j,show d::v=[d]++v from rfl,Action.below.product,h,
      List.append_assoc] at z
    exact ⟨_,_,z⟩
  · obtain ⟨a,u,z⟩ := q.2
    have y : full true 2=4::(full true 2).tail := rfl
    have k : (send 4 f).ones=(4+d)::Normal.move 4 v := by
      change Branch.sec f 4=_
      rw [Normal.uniform,show Branch.sec f 0=d::v from j]
      rfl
    rw [y,below,k,show (4+d)::Normal.move 4 v=[4+d]++Normal.move 4 v from rfl,
      Action.below.product,List.append_assoc] at z
    exact (mismatch e h z).elim

theorem paired (p : Lane true 0 f g) (q : Lane true 2 f g)
    (v : Lane false 0 g f) :
    ∃ k u w, f=ticks 0 k++root++u ∧ g=ticks 0 k++root++w ∧ u≠[] ∧ w≠[] := by
  induction f generalizing g with
  | nil => exact (short true 0 p.1).elim
  | cons a f ih =>
    cases g with
    | nil => exact (short false 0 v.1).elim
    | cons b g =>
      by_cases e : b=0
      · subst b
        have t := mustStart (by decide) v
        subst a
        obtain ⟨k,u,w,i,j,d⟩ := ih (strip (by decide) p) (strip (by decide) q)
          (strip (by decide) v)
        refine ⟨k+1,u,w,?_,?_,d⟩
        · rw [i];rfl
        · rw [j];rfl
      · obtain ⟨w,j,z⟩ := proper v.1 (force p q e)
        obtain ⟨x,y,k⟩ := v.2
        rw [j,Action.below.product,returned false (by unfold Low;decide),List.append_assoc] at k
        obtain ⟨u,i,t⟩ := proper p.1 ⟨_,_,k⟩
        exact ⟨0,u,w,i,j,t,z⟩

theorem drift {a d : Control}
    (h : Check true (mode true 0) 0 a d)
    (g : Check true (mode true 2) 2 a d)
    (t : Check false (mode false 0) 0 d a) :
    ∃ k u w, profile a=ticks 0 k++root++u ∧ profile d=ticks 0 k++root++w ∧
      u≠[] ∧ w≠[] :=
  paired (necessary h (by decide)) (necessary g (by decide)) (necessary t (by decide))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
