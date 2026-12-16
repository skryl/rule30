import Rule30.PentaPostMount

/-! The first high in the stationary trace gives the input length.
All disjoint earlier samples suffice to recover the whole original
word before any candidate ray crosses the station. -/
namespace Rule30.Penta.Post
set_option Elab.async false
open Rotor.Front.Pair.Compass.Queue (data)

def clip (q : Signal) (d : Nat) : Signal := fun t => if t<d then q t else false

def gap (q : Signal) : Nat → Nat
  | 0 => 0
  | n+1 => let g := gap q n; if q g then g else g+1

def offset (c : CTS.Program) (n : Nat) := 2*n+(data c).length+2
def extract (c : CTS.Program) (q : Signal) (n : Nat) :=
  List.ofFn fun i : Fin n => word q (offset c n-(i.val+2))

def load (c : CTS.Program) (q : Signal) (d : Nat) := extract c (clip q d) (gap (clip q d) d)

variable {q q' : Signal} {i d : Nat}

theorem clipped (a : ∀j<d, q j=q' j) : clip q d=clip q' d := by
  funext j
  by_cases e : j<d
  · rw [clip,clip,if_pos e,if_pos e,a _ e]
  rw [clip,clip,if_neg e,if_neg e]

theorem prior (q : Signal) (h : i<d) : clip q d i=q i := if_pos h

theorem gap_le (q : Signal) (n : Nat) : gap q n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [gap]
    split <;> omega

theorem gap_agree (e : ∀i<d, q i=q' i) : gap q d=gap q' d := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have h := gap_le q' n
    rw [gap,gap,ih (fun i l => e i (by omega))]
    rw [e _ (by omega)]

theorem prior_word (q : Signal) (h : i<d) : word (clip q d) i=word q i := by
  have g : ∀j<i, clip q d j=q j := fun j l => prior q (by omega)
  rw [word,word,read,read,prior q h,causal g]

variable (c : CTS.Program) (w : List Bool)

theorem offset_eq : offset c w.length = shift c w := by
  simp only [offset,shift,endAt,TrackOrigin.tag,List.length_cons,List.length_append]
  omega

theorem measured (d : Nat) : gap (trace (seed c w)) d=min d w.length := by
  induction d with
  | zero => simp [gap]
  | succ n ih =>
    rw [gap,ih]
    by_cases l : n<w.length
    · rw [Nat.min_eq_left (Nat.le_of_lt l),early c w l,if_neg (by decide)]
      omega
    rw [Nat.min_eq_right (Nat.le_of_not_lt l),lit,if_pos rfl]
    omega

theorem size (d : Nat) :
    (load c (trace (seed c w)) d).length=min d w.length := by
  rw [load,extract,List.length_ofFn,gap_agree (q':=trace (seed c w)) (fun i l => prior _ l),
    measured]

theorem contents {i : Nat} (e : i<w.length) :
    word (trace (seed c w)) (offset c w.length-(i+2)) = w[i] := by
  have g : i+2≤offset c w.length := by unfold offset;omega
  rw [word_at (clear c w),seed,←offset_eq,
    show -(↑(offset c w.length-(i+2)):Int)+↑(offset c w.length)=↑(i+1)+1 by omega,
    Observer.row,TrackOrigin.literalRow,
    TrackOrigin.tagBit c w (i+1) (by simp [TrackOrigin.tag];omega)]
  simp [TrackOrigin.tag,List.getElem_append_left e]

theorem loaded (e : shift c w < d) : load c (trace (seed c w)) d=w := by
  have y : w.length≤d := by unfold shift at e;omega
  rw [load,gap_agree (q':=trace (seed c w)) (fun i l => prior _ l),measured,Nat.min_eq_right y]
  refine List.ext_getElem (by simp [extract]) ?_
  intro i a b
  simp only [extract,List.getElem_ofFn]
  rw [prior_word _ (by rw [offset_eq];omega)]
  exact contents c w b

end Rule30.Penta.Post
