import Rule30.DoubleRelayBobbinScriptLatchCell

/-! Every generated controller state is legal and nonempty. The first normally stopping state now reproduces itself with exactly one broadcast flag forever. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Latch
open Track (Kind Controller Ready kind count sweep entry)
open Weave.Counter (Safe Move)
open Deck (Cell Item)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {Q : Type} {p : Program Q} {w : List (Cell Q)}

private theorem mode (g : Good p w) :
    kind (controller p) w=
      if kind (Deck.controller p) w=.halt then .broadcast else kind (Deck.controller p) w := by
  cases w with
  | nil => exact False.elim (g.active rfl)
  | cons a w => rfl

theorem live (g : Good p w) : kind (controller p) w≠.halt := by
  rw [mode g];split <;> simp_all

private theorem quiet (g : Good p w) (h : ¬Done p w) :
    ∀ x∈w,Deck.action p x≠.halt := by
  intro x e
  exact fun a => h ((g.ready.2.1 x e).symm.trans a)

private theorem ordinary (a : ∀x∈w,Deck.action p x≠.halt) :
    w.any (controller p).flag=w.any (Deck.controller p).flag ∧
    (∀b,w.flatMap ((controller p).output b)=w.flatMap ((Deck.controller p).output b)) ∧
    (∀b,sweep (controller p) b w=sweep (Deck.controller p) b w) := by
  induction w with
  | nil => exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
  | cons x w ih =>
    rw [List.forall_mem_cons] at a
    obtain ⟨d,e,f⟩ := ih a.2
    have k : (controller p).flag x=(Deck.controller p).flag x := if_neg a.1
    have l (b : Bool) : (controller p).output b x=(Deck.controller p).output b x :=
      if_neg a.1
    refine ⟨?_,fun b => ?_,fun b => ?_⟩
    · rw [List.any_cons,List.any_cons,k,d]
    · rw [List.flatMap_cons,List.flatMap_cons,l,e]
    rw [sweep,sweep,l,k,f]

theorem held (g : Good p w) (h : Done p w) :
    kind (controller p) w=.broadcast ∧ w.any (controller p).flag=true ∧
    Ready (controller p) w ∧ Track.step (controller p) w=w := by
  have t (x) (a : x∈w) : Deck.action p x=.halt := (g.ready.2.1 x a).trans h
  have f : count (controller p) w=1 := by
    unfold count
    rw [List.filter_congr (p:=(controller p).flag) (q:=key) (fun x a => if_pos (t x a))]
    exact g.marker
  have r : w.any (controller p).flag=true := by
    unfold count at f
    obtain ⟨x,xs,e⟩ := List.exists_cons_of_ne_nil
      (List.length_pos_iff.mp (Nat.lt_of_lt_of_eq (by decide : 0<1) f.symm))
    obtain ⟨a,b⟩ := List.mem_filter.mp
      (show x∈w.filter (controller p).flag by rw [e];simp)
    exact List.any_eq_true.mpr ⟨_,a,b⟩
  have k : kind (controller p) w=.broadcast := by unfold Done at h;rw [mode g,if_pos h]
  refine ⟨k,r,?_,?_⟩
  · rw [Ready,k]
    exact ⟨g.active,fun x a => if_pos (t x a),by simp,fun _ => Nat.le_of_eq f⟩
  have z (u : List (Cell Q)) (h : ∀x∈u, Deck.action p x=.halt) :
      u.flatMap ((controller p).output true)=u := by
    induction u with
    | nil => rfl
    | cons x u ih =>
      rw [List.forall_mem_cons] at h
      rw [List.flatMap_cons,ih h.2,
        show (controller p).output true x=[x] from if_pos h.1]
      rfl
  rw [Track.step,k,r]
  exact z w t

theorem unchanged (g : Good p w) (h : ¬Done p w) :
    kind (controller p) w=kind (Deck.controller p) w ∧
    Ready (controller p) w ∧
    Track.step (controller p) w=Track.step (Deck.controller p) w := by
  have a := quiet g h
  have k : kind (controller p) w=kind (Deck.controller p) w := by unfold Done at h;rw [mode g,if_neg h]
  have c : count (controller p) w=count (Deck.controller p) w :=
    congrArg List.length (List.filter_congr (fun x e => if_neg (a x e)))
  refine ⟨k,?_,?_⟩
  · rw [Ready,k,c]
    exact ⟨g.active,fun x e => Eq.trans (if_neg (a x e)) (g.ready.2.1 x e),
      g.ready.2.2⟩
  obtain ⟨d,e,f⟩ := ordinary a
  rw [Track.step,Track.step,k]
  cases kind (Deck.controller p) w <;> simp only [d,e,f]

theorem ready (g : Good p w) : Ready (controller p) w := by
  by_cases h : Done p w
  · exact (held g h).2.2.1
  exact (unchanged g h).2.1

theorem next (g : Good p w) : Good p (Track.step (controller p) w) := by
  by_cases h : Done p w
  · rw [(held g h).2.2.2];exact g
  rw [(unchanged g h).2.2]
  exact g.next h

end Rule30.DoubleRelay.Bobbin.Script.Latch
