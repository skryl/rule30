import Rule30.DoubleRelayBobbinTrackLatchEdgeCore

/-! A single read of a marked core produces the compact template of
its successor. The final selector position relative to its eastern
edge is the same as in the original simulation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)

variable {l : Lane} {s : Sym α} {v y : List (Sym α)}

theorem block (h : ok c l s=true) :
    view a l ((enlarge a).block c (tag a c) s)=
      view a l ((enlarge a).block c ((enlarge a).program c) s) := by
  have g := block_same a c h
  rw [←g]
  have e := cover a c ((body_site a c l s).mpr (((enlarge a).mem_slots c _ _).mpr h))
    (width c (enlarge a).B s)
  rw [show address a (.inr s)=(enlarge a).place s from rfl] at e
  exact e

theorem extent (v : List (Sym α)) :
    ((enlarge a).tape c (tag a c) v).length=((enlarge a).raw c v).length := by
  unfold Alphabet.raw
  induction v with
  | nil => simp only [Alphabet.tape,List.flatMap_nil]
  | cons s v ih =>
    rw [Alphabet.tape_cons,Alphabet.tape_cons,List.length_append,List.length_append,
      Alphabet.block_length,Alphabet.block_length,tag_length,Alphabet.program_length,ih]

theorem project (r : Trace c ((enlarge a).extra c) l v y) :
    view a l ((enlarge a).tape c (tag a c) v)=(enlarge a).scan c l v := by
  induction r with
  | @last l h =>
    have e : ok c l .last=true := by rcases h with rfl|rfl|rfl <;> rfl
    simp only [Alphabet.scan,Alphabet.raw,Alphabet.tape,List.flatMap_singleton]
    exact block a c e
  | @cons l s v t h _ ih =>
    have len : ((enlarge a).block c (tag a c) s).length=
        ((enlarge a).block c ((enlarge a).program c) s).length := by
      rw [Alphabet.block_length,Alphabet.block_length,tag_length,Alphabet.program_length]
    rw [Alphabet.split_scan _ _ _ h,Alphabet.tape_cons,view,
      pick_append (l.positive (enlarge a).base) (l.bound (enlarge a).base),
      len,Alphabet.next_offset _ _ h]
    have b := block a c (legal_ok h)
    unfold view at b ih
    rw [legal_stride h] at ih
    rw [b,ih]

theorem core_length (u : Word) (l : Lane) (i : inlet l) (v : List (Sym α)) :
    (core a c (tag a c) u v).length=(framed a c u v).length := by
  rw [core,framed,List.length_append,List.length_append,(cover_top a c u i).1,
    extent,body_length]

theorem core_view (u : Word) (i : inlet l) (r : Trace c ((enlarge a).extra c) l v y) :
    view a l (core a c (tag a c) u v)=view a l (framed a c u v) := by
  have k := cover_top a c u i
  have f : l.stride (enlarge a).B∣(top a (tag a c) u).length := by
    rw [k.1]
    exact panel_dvd a c l u
  rw [core,framed,view_append a _ _ f,view_append a _ _ (panel_dvd a c l u),k.2,
    project a c r,body_same a c r]

theorem produce (u : Word) (i : inlet l) (e : live l=true)
    (r : Trace c ((enlarge a).extra c) l v y) :
    ∃z,[false] ++ view a l (core a c (tag a c) u v)=core a c [true] z y := by
  obtain ⟨z,g⟩ := live_step a c u i e r
  refine ⟨z, recover a c ?_⟩
  rw [List.flatMap_append,restore,core_view a c u i r,List.flatMap_singleton]
  exact g

theorem end_core (u : Word) (i : inlet l) (r : Trace c ((enlarge a).extra c) l v y) :
    (l.offset (enlarge a).B+l.stride (enlarge a).B-
      (core a c (tag a c) u v).length%l.stride (enlarge a).B)%l.stride (enlarge a).B=
      l.stride (enlarge a).B/4 := by
  rw [core_length a c u l i]
  exact end_offset a c u r

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
