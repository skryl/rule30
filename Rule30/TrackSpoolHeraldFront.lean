import Rule30.TrackSpoolHeraldFixed

/-! On a stopping controller operation, the last low thinning has
a fixed prefix and suffix. The queue is still long. In particular
the marker does not rely on the almost-empty tape of a final drain. -/
namespace Rule30.TrackSpool.Herald
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {α : Type} (a : Alphabet α) (c : Controller α)
  {w : List α} {u : Word}

theorem lastFrame {b : Bool} {v : List (Sym α)} (g : Packed b w v) :
    ∃t,v=t++[.last] := by
  induction g with
  | done => exact ⟨[],rfl⟩
  | _ =>
    rename_i ih
    obtain ⟨t,rfl⟩ := ih
    exact ⟨_::t,rfl⟩

theorem padding (f : Frames a c w u) :
    ∃v : Word,u=v++Z (18*a.B-2) := by
  obtain ⟨v,g,rfl⟩ := f
  obtain ⟨t,rfl⟩ := lastFrame g
  rw [←List.cons_append,Alphabet.raw,Alphabet.tape_append,Alphabet.tape_cons _ _ _ .last]
  have l : a.tape c (a.program c) []=[] := rfl
  rw [l,List.append_nil,Alphabet.block,Track.width,Track.frame,
    show a.place .last=2 from rfl,←List.append_assoc]
  exact ⟨_,rfl⟩

theorem stopMark (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (g : Ready c w) (f : Frames a c w u) (j : kind c w=.halt) :
    u.length%2^(a.h+2)=2^a.h := by
  obtain ⟨v,p,rfl⟩ := f
  obtain ⟨t,q,_⟩ := trace c (a.extra c) ne g (.junk p)
  have d := a.end_offset c q
  rw [entry,j] at d
  have e : Lane.stop.stride a.B=2^(a.h+2) := by
    rw [Lane.stride,Alphabet.B,Nat.pow_succ 2 (a.h+1),Nat.mul_comm 2]
  rw [e,show Lane.stop.offset a.B=2^(a.h+1) from rfl] at d
  exact finish_mod d

theorem wide (f : Frames a c w u) :
    2^a.h*(32*a.capacity c)≤u.length := by
  obtain ⟨v,p,rfl⟩ := f
  rw [Alphabet.raw,Alphabet.tape_cons,Alphabet.block_junk,List.length_append,
    Alphabet.program_length,Alphabet.size,Alphabet.B,Nat.pow_succ]
  have e : 16*(2^a.h*2)=2^a.h*32 := by omega
  rw [e,Nat.mul_assoc];omega

theorem lastLow (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (g : Ready c w) (f : Frames a c w u) (j : kind c w=.halt) :
    ∃k v,7*a.capacity c≤k ∧
      (Track.machine (a.program c)).state (false,u) a.h=(false,v) ∧
      v.length=4*k+1 ∧ v[0]?=some true ∧ v[2]?=some false ∧ v[4*k]?=some false := by
  let k := u.length/2^(a.h+2)
  have l := stopMark a c ne g f j
  have e : u.length=2^a.h*(4*k+1) := by
    have d : 2^(a.h+2)*k+2^a.h=u.length := by rw [←l];exact Nat.div_add_mod _ _
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←d,Nat.pow_add]
  have lo := wide a c f
  rw [e] at lo
  have n := Nat.le_of_mul_le_mul_left lo (Nat.two_pow_pos _)
  obtain ⟨v,q,m,z⟩ := down (a.program c) u a.h _ e
  refine ⟨k,v,by omega,q,m,?_,?_,?_⟩
  · rw [z,Nat.mul_zero]
    obtain ⟨t,p,rfl⟩ := f
    rw [Alphabet.raw,Alphabet.tape_cons,Alphabet.block_junk,
      List.getElem?_append_left (show 0 < (a.program c).length from size a c .odd),starts]
  · rw [z,←Nat.pow_succ]
    obtain ⟨t,p,rfl⟩ := f
    rw [Alphabet.raw,Alphabet.tape_cons,Alphabet.block_junk,
      List.getElem?_append_left (show 2^a.h.succ < (a.program c).length from size a c .stop)]
    exact tag a c .stop
  obtain ⟨t,eq⟩ := padding a c f
  rw [eq,List.length_append,Z_length,Nat.mul_add,Nat.mul_one] at e
  have b : a.B=2^a.h*2 := by rw [Alphabet.B,Nat.pow_succ]
  have p := Nat.two_pow_pos a.h
  rw [z,eq,List.getElem?_append_right (by omega),Z,List.getElem?_replicate,if_pos (by omega)]

end Rule30.TrackSpool.Herald
