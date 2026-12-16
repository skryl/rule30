import Rule30.DoubleRelayBobbinTrackCode

/-! On each live lane read exactly one short expansion, including
its two alignment margins. The two stop lanes erase every high. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Alphabet
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
variable {α : Type} (a : Alphabet α) (c : Controller α)

theorem tape_append (P : Word) (u v : List (Sym α)) :
    a.tape c P (u++v) = a.tape c P u ++ a.tape c P v :=
  List.flatMap_append

theorem tape_cons (P : Word) (s : Sym α) (v : List (Sym α)) :
    a.tape c P (s::v) = a.block c P s ++ a.tape c P v := rfl

theorem tape_junk (k : Nat) :
    a.tape c [true] (List.replicate k .junk)=List.replicate k true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,tape_cons,block_junk,ih,List.replicate_succ]
    rfl

theorem zero_emit (P : Word) (k : Nat) : (Z k).flatMap (emit P)=Z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold Z at *
    rw [List.replicate_succ,List.flatMap_cons,ih];rfl

theorem restore_block (P : Word) (s : Sym α) :
    (a.block c [true] s).flatMap (emit P)=a.block c P s := by
  simp only [block,frame,List.flatMap_append,zero_emit,List.flatMap_singleton]
  rfl

theorem restore (P : Word) (v : List (Sym α)) :
    (a.tape c [true] v).flatMap (emit P)=a.tape c P v := by
  induction v with
  | nil => rfl
  | cons s v ih => rw [tape_cons,List.flatMap_append,restore_block,ih,tape_cons]

theorem read_block {l : Lane} {s : Sym α} (d : ok c l s=true) :
    pick (l.stride a.B) (l.offset a.B) (a.block c (a.program c) s) =
      Z (a.front l s) ++ a.payload c l s ++ Z (a.back c l s) := by
  have dvd : l.stride a.B ∣ (a.program c).length := by
    rw [program_length]
    exact (a.sound c).stride l
  rw [block,pick_frame l _ _ _ a.base dvd,a.read c d]
  rfl

theorem erased {l : Lane} {s : Sym α} (d : ok c l s=true) (e : live l=false) :
    ∃k, pick (l.stride a.B) (l.offset a.B) (a.block c (a.program c) s) = Z k := by
  rw [read_block a c d]
  unfold payload
  rw [e,if_neg (by decide),←Z_add,←Z_add]
  exact ⟨_,rfl⟩

theorem filled {l : Lane} {s : Sym α} (d : ok c l s=true) (e : live l=true) :
    pick (l.stride a.B) (l.offset a.B) (a.block c (a.program c) s) =
      a.tape c [true] (expand c (a.extra c) l s) := by
  by_cases h : s=.junk
  · subst s
    rw [block_junk,expand,tape_junk]
    have t := a.read c d
    rw [Lane.addr,show a.place .junk=0 from rfl,Nat.zero_mod,Nat.sub_zero,
      Nat.add_mod_right,Nat.mod_eq_of_lt (l.bound a.base),payload,e,if_pos rfl] at t
    exact t
  rw [a.read_block c d,a.trimmed c h e,
    trim_restore _ (a.left_guard c l s) (a.right_guard c h e)]
  have x : expand c (a.extra c) l s =
      (parts c l s).1 :: (List.replicate (a.extra c l s) .junk ++ (parts c l s).2) := by
    cases s <;> first | contradiction | rfl
  have y : a.extra c l s=a.room c l+a.front l s+a.back c l s-
      (a.left c l s).length-(a.right c l s).length := by
    cases s <;> first | contradiction | rfl
  rw [x,tape_cons,tape_append,tape_junk,y,List.append_assoc]
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Alphabet
