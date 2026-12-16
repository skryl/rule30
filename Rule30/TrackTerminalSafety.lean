import Rule30.TrackTerminal

/-! A marker can start at the second bit of an empty reply. The
argument allows that one-bit ambiguity. No command address, scan
boundary, or shared starting position is supplied to the listener. -/
namespace Rule30.TrackTerminal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open CTS (Program Config)
set_option Elab.async false

variable {p : Program} {v : View} {c : Config p} {Q w : Word} {H : Prop}

def Spaced (v : View) (c : Config p) :=
  ∀j, let a := iterateSource CTS.next c j
      written a≠[] → gap v≤(digits v (CTS.next a).tape).length

theorem safe (h : Spaced v c) (n i : Nat) : ¬Report v (trace v c n) i := by
  induction n generalizing c i with
  | zero => simp [trace,Report,Hit]
  | succ n ih =>
    have later : Spaced v (CTS.next c) := fun j => h (j+1)
    intro a
    rw [trace,portion] at a
    split at a
    · exact ih later _ (a.tail (a.1.after _))
    rename_i e
    rw [List.append_assoc] at a
    have b := a.tail (a.1.after _)
    let k := i-(digits v c.tape).length
    by_cases l : (mark v).length≤k
    · exact ih later _ (b.tail l)
    have g : (mark v).length≤gap v := by cases v <;> decide
    have f : Hit v (trace v (CTS.next c) n) (k+gap v-(mark v).length) :=
      b.2.tail (by omega)
    have z := before _ _ _ _ f
    have r : gap v≤(digits v (CTS.next c).tape).length := h 0 e
    omega

theorem data_size (x : Word) : (digits .empty x).length=x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [digits,List.flatMap_cons,List.length_append,←digits,ih,List.length_cons]
    cases b <;> simp [digit,Nat.add_comm]

theorem bit_size {x : Word} (h : Latch.Order.Guard x) :
    11*x.length≤6*(digits .raw x).length := by
  induction h with
  | nil => exact Nat.zero_le _
  | low _ ih =>
    rw [digits,List.flatMap_cons,List.length_append,←digits,List.length_cons,
      show (digit .raw false).length=2 by rfl]
    omega
  | @high x _ ih =>
    let u : Word := [true,false,false,false,false,false]
    change 11*(u++x).length≤6*(digits .raw (u++x)).length
    rw [List.length_append,digits,List.flatMap_append,List.length_append,←digits,←digits,
      show u.length=6 by rfl,show (digits .raw u).length=11 by rfl]
    omega

theorem positive (a : Config (Latch.table Q)) (h : written a≠[]) :
    8≤(written a).length := by
  unfold written at h ⊢
  split
  · have f : ((Latch.table Q).rules a.phase).length ∈
        (List.ofFn (Latch.table Q).rules).map List.length :=
      List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨a.phase,rfl⟩,rfl⟩
    rw [Latch.lengths] at f
    simp only [List.mem_cons,List.not_mem_nil,or_false] at f
    rename_i e
    rw [if_pos e] at h
    have l := List.length_pos_iff.mpr h
    omega
  rename_i e
  rw [if_neg e] at h
  contradiction

theorem wide (g : Latch.Emitter Q w H) (z : ¬H) (j : Nat) :
    12≤(iterateSource CTS.next (Latch.initial Q w) j).tape.length :=
  Nat.le_trans (Nat.mul_le_mul_left 6 (Latch.Width.ongoing g z j))
    (Latch.Order.guarded Q w j).enough

theorem separated (g : Latch.Emitter Q w H) (z : ¬H) (v : View) :
    Spaced v (Latch.initial Q w) := by
  intro j
  let a := iterateSource CTS.next (Latch.initial Q w) j
  change written a≠[] → gap v≤(digits v (CTS.next a).tape).length
  intro e
  have l : 12≤a.tape.length := wide g z j
  have r : 8≤(written a).length := positive (Q:=Q) a e
  have d : 19≤(CTS.next a).tape.length := by
    rw [shifted,List.length_append,List.length_drop]
    omega
  cases v
  · rw [data_size,gap];omega
  have f : Latch.Order.Guard (CTS.next a).tape := by
    have b : Latch.Order.Guard (iterateSource CTS.next (Latch.initial Q w) (j+1)).tape :=
      Latch.Order.guarded Q w (j+1)
    rw [Code.plus] at b
    exact b
  have := bit_size f
  rw [gap]
  omega

theorem sound (g : Latch.Emitter Q w H) (v : View) (n i : Nat)
    (d : Report v (trace v (Latch.initial Q w) n) i) : H :=
  Classical.byContradiction fun z => safe (separated g z v) _ _ d

end Rule30.TrackTerminal
