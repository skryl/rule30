import Rule30.TrackSpoolSwitchCommand

/-! Prepend **one** copy of the fixed program to an ordinary compiled
word. This is the existing junk symbol of the Track representation.
It replicates on every live command and vanishes on the stop lane.
The very first selected bit now distinguishes those two cases.
All eight cyclic-tag rules are unchanged. -/
namespace Rule30.TrackSpool.Herald
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {α : Type} (a : Alphabet α) (c : Controller α)

def input (w : List α) := a.program c ++ a.input c w
def Frames (w : List α) (u : Word) :=
  ∃v,Packed true w v ∧ u=a.raw c (.junk::v)

theorem load {w : List α} (h : w≠[]) : Frames a c w (input a c w) := by
  refine ⟨_,initial h,?_⟩
  rw [input,Alphabet.input,Alphabet.raw,Alphabet.raw,Alphabet.tape_cons,Alphabet.block_junk]

theorem represents {w : List α} {u : Word} (f : Frames a c w u) :
    a.Represents c w u := by
  obtain ⟨v,g,d⟩ := f
  exact ⟨_,.junk g,d⟩

theorem room (l : Lane) : 0<a.room c l := by
  have s := a.base
  rw [Alphabet.room,Nat.lt_div_iff_mul_lt (l.positive s),Nat.zero_mul,
    Alphabet.size]
  have e : 16*a.B≤16*a.B*a.capacity c :=
    Nat.le_mul_of_pos_right _ (a.capacity_pos c)
  cases l <;> simp only [Lane.stride] <;> omega

theorem tag (l : Lane) : (a.program c)[l.offset a.B]?=some (live l) := by
  have e := a.read c (l:=l) (s:=.junk) rfl
  rw [Lane.addr,show a.place .junk=0 from rfl,Nat.zero_mod,Nat.sub_zero,
      Nat.add_mod_right,Nat.mod_eq_of_lt (l.bound a.base)] at e
  have h := pick_at_of_pos (l.positive a.base) (l.offset a.B) (a.program c) 0
  rw [e,Nat.mul_zero,Nat.zero_add,Alphabet.payload] at h
  rw [←h]
  cases live l <;> simp [Z,List.getElem?_replicate,room a c l]

theorem starts : (a.program c)[0]?=some true := tag a c .odd

theorem size (l : Lane) : l.offset a.B<(a.program c).length := by
  by_cases e : l.offset a.B<(a.program c).length
  · exact e
  have g := tag a c l
  rw [List.getElem?_eq_none (Nat.le_of_not_gt e)] at g
  contradiction

theorem extend (j : Nat) {w : List α} {v : List (Sym α)} (p : Packed true w v) :
    Packed true w (List.replicate j .junk++v) := by
  induction j with
  | zero => exact p
  | succ j ih => exact .junk ih

variable {w : List α} {u : Word}

theorem command (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (g : Ready c w) (f : Frames a c w u) :
    ∃h,u.length%2^(h+2)=2^h ∧ u[2^(h+1)]?=some (live (entry c w)) ∧
      (if kind c w = .halt then ∃n,Select (a.program c) u h=List.replicate n false
       else Frames a c (Track.step c w) (Select (a.program c) u h)) := by
  obtain ⟨v,p,rfl⟩ := f
  obtain ⟨t,q,b⟩ := trace c (a.extra c) ne g p
  have r : Trace c (a.extra c) (entry c w) (.junk::v)
      (expand c (a.extra c) (entry c w) .junk++t) := .cons (s:=.junk) rfl q
  obtain ⟨h,s,o⟩ := entry_case a c w
  have d := a.end_offset c r
  rw [s,o] at d
  refine ⟨h,finish_mod d,?_,?_⟩
  · rw [←o,Alphabet.raw,Alphabet.tape_cons,Alphabet.block_junk,
      List.getElem?_append_left (size a c _),tag]
  have y : Select (a.program c) (a.raw c (.junk::v)) h =
      (a.scan c (entry c w) (.junk::v)).flatMap (emit (a.program c)) := by
    rw [Select,Alphabet.scan,s,o]
  rw [y]
  split
  next j =>
    have k : live (entry c w)=false := by rw [entry,j];rfl
    obtain ⟨n,e⟩ := a.scan_stop c r k
    rw [e,Alphabet.zero_emit];exact ⟨n,rfl⟩
  next j =>
    rw [a.scan_live c r ((entry_live c w).mpr j),Alphabet.restore]
    have e : 0<a.extra c (entry c w) .junk := room _ _ _
    obtain ⟨z,u⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt e)
    rw [expand,u,List.replicate_succ,List.cons_append]
    exact ⟨_,extend z (b j),rfl⟩

end Rule30.TrackSpool.Herald
