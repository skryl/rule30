import Rule30.DoubleRelayBobbinTrackLatchHead

/-! The complete header always starts with one lead frame.
It can grow an arbitrary mixture of filler frames and bare payloads.
This growth neither changes the stride nor needs a schedule. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α) {l : Lane}

theorem bare_project (l : Lane) :
    view a l (bank a c)=(enlarge a).payload c l .junk := by
  have h : ok c l .junk=true := rfl
  have y := body_read a c h
  rw [Lane.addr,show (enlarge a).place .junk=0 from rfl,Nat.zero_mod,Nat.sub_zero,
    Nat.add_mod_right,Nat.mod_eq_of_lt (l.bound (enlarge a).base)] at y
  exact y

theorem rimCell_dvd (b : Bool) (l : Lane) :
    l.stride (enlarge a).B ∣ (rimCell a c b).length := by
  cases b
  · exact bank_dvd a c l
  exact head_dvd a c l true

theorem rimCell_expand (b : Bool) (i : inlet l) (e : live l=true) :
    ∃u,(view a l (rimCell a c b)).flatMap (emit (bank a c))=rim a c u := by
  cases b
  · refine ⟨List.replicate ((enlarge a).room c l) false,?_⟩
    rw [rimCell,if_neg (by decide),bare_project,Alphabet.payload,e,if_pos rfl,rim_junk]
  obtain ⟨u,h⟩ := head_expand a c true i e
  exact ⟨true::u,h⟩

theorem rim_expand (u : Word) (i : inlet l) (e : live l=true) :
    ∃v,(view a l (rim a c u)).flatMap (emit (bank a c))=rim a c v := by
  induction u with
  | nil =>
    refine ⟨[],?_⟩
    have q : view a l []=[] := by
      rw [←List.length_eq_zero_iff,view,pick_length,List.length_nil]
      exact Nat.div_eq_of_lt (by have := l.positive (enlarge a).base;omega)
    simp only [rim,List.flatMap_nil,q]
  | cons b u ih =>
    obtain ⟨v,h⟩ := ih
    obtain ⟨w,g⟩ := rimCell_expand a c b i e
    refine ⟨w++v,?_⟩
    rw [rim,List.flatMap_cons,←rim,view_append a _ _ (rimCell_dvd a c b l),
      List.flatMap_append,g,h]
    exact List.flatMap_append.symm

theorem panel_expand (u : Word) (i : inlet l) (e : live l=true) :
    ∃v,[false] ++ (view a l (panel a c u)).flatMap (emit (bank a c))=panel a c v := by
  obtain ⟨v,h⟩ := rim_expand a c u i e
  obtain ⟨w,g⟩ := head_expand a c false i e
  refine ⟨w++v,?_⟩
  rw [panel,view_append a _ _ (head_dvd a c l false),List.flatMap_append,h,
    ←List.append_assoc,show [false]=Z (!false).toNat by rfl,g,List.append_assoc,panel]
  simp only [rim,List.flatMap_append]

theorem rimCell_erase (b : Bool) (i : inlet l) (e : live l=false) :
    ∃n,view a l (rimCell a c b)=Z n := by
  cases b
  · rw [rimCell,if_neg (by decide),bare_project,Alphabet.payload,e,if_neg (by decide)]
    exact ⟨_,rfl⟩
  exact head_erase a c true i e

theorem rim_erase (u : Word) (i : inlet l) (e : live l=false) :
    ∃n,view a l (rim a c u)=Z n := by
  induction u with
  | nil =>
    refine ⟨0,?_⟩
    rw [show rim a c []=[] by simp [rim],show Z 0=[] by rfl,
      ←List.length_eq_zero_iff,view,pick_length,List.length_nil]
    exact Nat.div_eq_of_lt (by have := l.positive (enlarge a).base;omega)
  | cons b u ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨m,g⟩ := rimCell_erase a c b i e
    rw [rim,List.flatMap_cons,←rim,view_append a _ _ (rimCell_dvd a c b l),g,h,←Z_add]
    exact ⟨_,rfl⟩

theorem panel_erase (u : Word) (i : inlet l) (e : live l=false) :
    ∃n,view a l (panel a c u)=Z n := by
  obtain ⟨n,h⟩ := rim_erase a c u i e
  obtain ⟨m,g⟩ := head_erase a c false i e
  rw [panel,view_append a _ _ (head_dvd a c l false),g,h,←Z_add]
  exact ⟨_,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch
