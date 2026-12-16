import Rule30.DoubleRelayBobbinTrackRead
import Rule30.DoubleRelayBobbinTrackOffset
import Rule30.DoubleRelayBobbinTrackEntry

/-! A legal sweep is a single projection of the complete binary word.
Its outgoing phase proves that the length selects precisely this projection,
without an external phase setting on the next sweep. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

theorem pick_next {M z : Nat} (h : 0<M) (l : z<M) (x y : Word) :
    (z+M-(x++y).length%M)%M=(((z+M-x.length%M)%M)+M-y.length%M)%M := by
  have xh := pick_offset h l x
  have yh := pick_offset h (Nat.mod_lt (z+M-x.length%M) h) y
  have xy := pick_offset h l (x++y)
  rw [pick_append h l,List.length_append,Nat.mul_add,List.length_append] at xy
  rw [List.length_append]
  omega

namespace Alphabet
variable {α : Type} (a : Alphabet α) (c : Controller α)

def raw (v : List (Sym α)) := a.tape c (a.program c) v
def scan (l : Lane) (v : List (Sym α)) := pick (l.stride a.B) (l.offset a.B) (a.raw c v)

theorem even_B : 2∣a.B := by rw [B,Nat.pow_succ];exact Nat.dvd_mul_left _ _

theorem next_offset {l : Lane} {s : Sym α} (e : legal c l s) :
    (l.offset a.B+l.stride a.B-
      (a.block c (a.program c) s).length%l.stride a.B)%l.stride a.B =
      (next c l s).offset a.B := by
  rw [block_length,program_length]
  exact legal_next e a.base (a.size_dvd c) a.even_B

theorem end_offset {l : Lane} {v t : List (Sym α)} (r : Trace c (a.extra c) l v t) :
    (l.offset a.B+l.stride a.B-(a.raw c v).length%l.stride a.B)%l.stride a.B =
      l.stride a.B/4 := by
  induction r with
  | last h =>
    rw [raw,tape,List.flatMap_singleton,block_length,program_length]
    exact final_next c h a.base (a.size_dvd c)
  | @cons l s v t h _ ih =>
    rw [raw,tape_cons,pick_next (l.positive a.base) (l.bound a.base),a.next_offset c h]
    rw [legal_stride h] at ih
    exact ih

theorem split_scan {l : Lane} {s : Sym α} (v : List (Sym α)) (e : legal c l s) :
    a.scan c l (s::v) =
      pick (l.stride a.B) (l.offset a.B) (a.block c (a.program c) s) ++
        a.scan c (next c l s) v := by
  unfold scan raw
  rw [tape_cons,pick_append (l.positive a.base) (l.bound a.base),a.next_offset c e,
    legal_stride e]

theorem scan_live {l : Lane} {v t : List (Sym α)} (r : Trace c (a.extra c) l v t)
    (e : live l=true) : a.scan c l v=a.tape c [true] t := by
  induction r with
  | @last l h =>
    have q : ok c l .last=true := by rcases h with rfl|rfl|rfl <;> rfl
    rw [scan,raw,tape,List.flatMap_singleton]
    exact a.filled c q e
  | cons h _ ih =>
    rw [split_scan _ _ _ h,a.filled c (legal_ok h) e,ih ((legal_live h).trans e),tape_append]

theorem scan_stop {l : Lane} {v t : List (Sym α)} (r : Trace c (a.extra c) l v t)
    (e : live l=false) : ∃n,a.scan c l v=Z n := by
  induction r with
  | @last l h =>
    have q : ok c l .last=true := by rcases h with rfl|rfl|rfl <;> rfl
    rw [scan,raw,tape,List.flatMap_singleton]
    exact a.erased c q e
  | cons h _ ih =>
    obtain ⟨i,p⟩ := a.erased c (legal_ok h) e
    obtain ⟨j,f⟩ := ih ((legal_live h).trans e)
    rw [split_scan _ _ _ h,p,f,←Z_add]
    exact ⟨_,rfl⟩

end Alphabet
end Rule30.DoubleRelay.Bobbin.Track
