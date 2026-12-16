import Rule30.DoubleRelayBobbinTrackLatchHead

/-! Extra requests have no effect at any ordinary frame address.
Therefore all previously verified controller traces carry over to
the new substitution without changing their lengths or projections. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α) {l : Lane}
    {s : Sym α} {v t : List (Sym α)}

def body (v : List (Sym α)) := (enlarge a).tape c (bank a c) v

theorem block_length (s : Sym α) : ((enlarge a).block c (bank a c) s).length=
    ((enlarge a).block c ((enlarge a).program c) s).length := by
  rw [Alphabet.block_length,Alphabet.block_length,bank_length,Alphabet.program_length]

theorem body_length (v : List (Sym α)) :
    (body a c v).length=((enlarge a).raw c v).length := by
  unfold body Alphabet.raw
  induction v with
  | nil => rfl
  | cons s v ih =>
    rw [Alphabet.tape_cons,Alphabet.tape_cons,List.length_append,List.length_append,block_length,ih]

theorem block_same (h : ok c l s=true) :
    view a l ((enlarge a).block c (bank a c) s)=
    view a l ((enlarge a).block c ((enlarge a).program c) s) := by
  rw [view,Alphabet.read_block _ _ h,Alphabet.block,pick_frame l _ _ _
    (enlarge a).base (bank_dvd a c l),body_read a c h]
  rfl

theorem body_same (r : Trace c ((enlarge a).extra c) l v t) :
    view a l (body a c v)=(enlarge a).scan c l v := by
  induction r with
  | @last l h =>
    have e : ok c l .last=true := by rcases h with rfl|rfl|rfl <;> rfl
    rw [body,Alphabet.scan,Alphabet.raw,Alphabet.tape,Alphabet.tape,
      List.flatMap_singleton,List.flatMap_singleton]
    exact block_same a c e
  | @cons l s v t h _ ih =>
    rw [Alphabet.split_scan _ _ _ h,body,Alphabet.tape_cons,view,
      pick_append (l.positive (enlarge a).base) (l.bound (enlarge a).base),
      block_length,Alphabet.next_offset _ _ h]
    have b := block_same a c (legal_ok h)
    unfold view at b ih
    rw [legal_stride h] at ih
    rw [b,←body,ih]

theorem body_expand (r : Trace c ((enlarge a).extra c) l v t) (e : live l=true) :
    (view a l (body a c v)).flatMap (emit (bank a c))=body a c t := by
  rw [body_same a c r,Alphabet.scan_live _ _ r e,Alphabet.restore]
  rfl

theorem body_erase (r : Trace c ((enlarge a).extra c) l v t) (e : live l=false) :
    ∃n,view a l (body a c v)=Z n := by
  rw [body_same a c r]
  exact Alphabet.scan_stop _ _ r e

end Rule30.DoubleRelay.Bobbin.Track.Latch
