import Rule30.DoubleRelayBobbinTrackShape
import Rule30.DoubleRelayBobbinTrackCompiler

/-! Each input letter and the end marker supply one copy of the shared
program. Only their framing costs depend on the actual letters. The
ordinary cyclic-tag input uses eight bits per framed bit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Alphabet
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)

private theorem mark_count (w : List α) :
    (mark true w ++ [Sym.last]).length=w.length+1 := by
  cases w <;> simp [mark]

theorem tape_length (P : Word) (v : List (Sym α)) :
    (a.tape c P v).length=v.length*P.length+(v.map (width c a.B)).sum := by
  induction v with
  | nil => simp [tape]
  | cons s v ih =>
    rw [tape_cons,List.length_append,block_length,ih,List.length_cons,Nat.succ_mul,
      List.map_cons,List.sum_cons]
    omega

theorem input_length (w : List α) :
    (a.input c w).length=(w.length+1)*a.size c+
      ((mark true w ++ [Sym.last]).map (width c a.B)).sum := by
  rw [input,raw,tape_length,program_length,mark_count]

theorem tape_length_ge (P : Word) (v : List (Sym α)) (h : Sym.junk∉v) :
    v.length*(P.length+16*a.B)≤(a.tape c P v).length := by
  induction v with
  | nil => simp
  | cons s v ih =>
    rw [List.mem_cons,not_or] at h
    rw [tape_cons,List.length_append,block_length,List.length_cons,
      Nat.succ_mul,Nat.add_comm (_*_)]
    exact Nat.add_le_add (Nat.add_le_add_left (width_lo c a.B (Ne.symm h.1)) _) (ih h.2)

theorem input_lower (w : List α) :
    (w.length+1)*(a.size c+16*a.B)≤(a.input c w).length := by
  have h := a.tape_length_ge c (a.program c) (mark true w ++ [Sym.last])
    (by cases w <;> simp [mark])
  rw [a.program_length c,mark_count] at h
  exact h

theorem input_bound (w : List α) :
    (a.input c w).length≤(w.length+1)*(a.size c+20*a.B) := by
  have h := a.tape_length_le c (a.program c) (mark true w ++ [Sym.last])
  rw [a.program_length c,mark_count] at h
  exact h

theorem literal_lower (w : List α) :
    8*((w.length+1)*(a.size c+16*a.B))≤(Weave.input (a.input c w)).length := by
  rw [Weave.length]
  exact Nat.mul_le_mul_left _ (a.input_lower c w)

theorem literal_bound (w : List α) :
    (Weave.input (a.input c w)).length≤8*((w.length+1)*(a.size c+20*a.B)) := by
  rw [Weave.length]
  exact Nat.mul_le_mul_left _ (a.input_bound c w)

theorem literal_polynomial (w : List α) :
    (Weave.input (a.input c w)).length≤8*((w.length+1)*
      (64*(3*a.n+2)*((a.maxOutput c+2)*(1+80*(3*a.n+2)))+80*(3*a.n+2))) := by
  apply Nat.le_trans (a.literal_bound c w)
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  have p := a.program_bound c
  rw [a.program_length c] at p
  exact Nat.add_le_add p (by have := a.B_bound;omega)

end Rule30.DoubleRelay.Bobbin.Track.Alphabet
