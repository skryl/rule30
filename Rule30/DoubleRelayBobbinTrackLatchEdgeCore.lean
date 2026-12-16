import Rule30.DoubleRelayBobbinTrackLatchEdgeMark

/-! Retarget the complete production, not just its decoded letters.
The bank is a prefix code with the one-letter zero. Inverting the old
production recovers a compact template to expand at the marked bank. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)

variable {l : Lane}

theorem support (l : Lane) (h : live l=true) :
    view a l (bank a c)=List.replicate ((enlarge a).room c l) true := by
  rw [bare_project,Alphabet.payload,if_pos h]

theorem bank_start : (bank a c)[0]?=some true := by
  have y := congrArg (·[0]?) (support a c .odd rfl)
  simp only [view,pick_at_of_pos (Lane.odd.positive (enlarge a).base),Nat.mul_zero,
    Nat.zero_add,List.getElem?_replicate] at y
  rw [if_pos _] at y
  · exact y
  have := (enlarge a).min_room c .odd
  have := (enlarge a).capacity_pos c
  omega

theorem recover {u v : Word}
    (h : u.flatMap (emit (bank a c))=v.flatMap (emit (bank a c))) : u=v := by
  obtain ⟨y,g⟩ : ∃y,bank a c=true::y := by
    generalize t : bank a c=b
    have := bank_start a c
    rw [t] at this
    cases b with
    | nil => contradiction
    | cons k z =>
      have : k=true := Option.some.inj this
      exact ⟨z,by rw [this]⟩
  rw [g] at h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => cases b <;> contradiction
  | cons b u ih =>
    cases v with
    | nil => cases b <;> contradiction
    | cons d v =>
      by_cases z : b=d
      · subst d
        rw [List.flatMap_cons,List.flatMap_cons,List.append_cancel_left_eq] at h
        rw [ih h]
      cases b <;> cases d <;> simp_all [emit]

def filler (B : Word) (b : Bool) := if b then headBlock a true B else B
def top (B u : Word) := headBlock a false B ++ u.flatMap (filler a B)
def core (B u : Word) (v : List (Sym α)) :=
  top a B u ++ (enlarge a).tape c B v

theorem restore (B u : Word) (v : List (Sym α)) :
    (core a c [true] u v).flatMap (emit B)=core a c B u v := by
  have one (b : Bool) : (headBlock a b [true]).flatMap (emit B)=headBlock a b B := by
    simp only [headBlock,frame,List.flatMap_append,Alphabet.zero_emit,List.flatMap_singleton]
    rfl
  have e : (u.flatMap (filler a [true])).flatMap (emit B)=u.flatMap (filler a B) := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      rw [List.flatMap_cons,List.flatMap_append,ih,List.flatMap_cons]
      cases b
      · simp only [filler,Bool.false_eq_true,if_false,List.flatMap_singleton];rfl
      simp only [filler,if_true,one]
  rw [core,top,List.flatMap_append,List.flatMap_append,one,e,Alphabet.restore]
  rfl

theorem cover {s : Symbol α} (h : (l,s)∈sites a c) (w : Nat) :
    view a l (frame (tag a c) (address a s) w)=
      view a l (frame (bank a c) (address a s) w) := by
  rw [view,pick_frame l _ _ _ (enlarge a).base (tag_dvd a c l),
    pick_frame l _ _ _ (enlarge a).base (bank_dvd a c l),same a c h]

theorem cover_top (u : Word) (i : inlet l) :
    (top a (tag a c) u).length=(panel a c u).length ∧
      view a l (top a (tag a c) u)=view a l (panel a c u) := by
  have z (b : Bool) :
      (headBlock a b (tag a c)).length=(headBlock a b (bank a c)).length ∧
      view a l (headBlock a b (tag a c))=view a l (headBlock a b (bank a c)) := by
    have := port_inside a b
    exact ⟨by rw [head_length_bank,headBlock,frame_length _ (by omega),tag_length,bank_length],
      cover a c ((head_site a c l b).mpr i) _⟩
  have e (b : Bool) :
      (filler a (tag a c) b).length=(rimCell a c b).length ∧
      view a l (filler a (tag a c) b)=view a l (rimCell a c b) := by
    cases b
    · simp only [filler,rimCell,Bool.false_eq_true,if_false]
      refine ⟨(tag_length a c).trans (bank_length a c).symm,?_⟩
      have y := same a c ((body_site a c l .junk).mpr (((enlarge a).mem_slots c l .junk).mpr rfl))
      rw [show address a (.inr .junk)=0 from rfl,Lane.addr,Nat.zero_mod,Nat.sub_zero,
        Nat.add_mod_right,Nat.mod_eq_of_lt (l.bound (enlarge a).base)] at y
      exact y
    simp only [filler,rimCell,if_true]
    exact z true
  have r : (u.flatMap (filler a (tag a c))).length=(rim a c u).length ∧
      view a l (u.flatMap (filler a (tag a c)))=view a l (rim a c u) := by
    induction u with
    | nil => simp only [rim,List.flatMap_nil,and_self]
    | cons b u ih =>
      rw [rim,List.flatMap_cons,List.flatMap_cons,←rim,List.length_append,List.length_append,
        (e b).1,ih.1,view_append a (l:=l) (filler a (tag a c) b) _ (by rw [(e b).1];exact rimCell_dvd a c b l),
        view_append a _ _ (rimCell_dvd a c b l),(e b).2,ih.2]
      exact ⟨rfl,rfl⟩
  rw [top,panel,List.length_append,List.length_append,(z false).1,r.1,
    view_append a (l:=l) (headBlock a false (tag a c)) _ (by rw [(z false).1];exact head_dvd a c l false),
    view_append a _ _ (head_dvd a c l false),(z false).2,r.2]
  exact ⟨rfl,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
