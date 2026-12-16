import Rule30.DoubleRelayBobbinWeaveCounter

/-! A linear-size initial word and an explicit decoder at instruction
boundaries. The level supplied to the mathematical invariant is
recovered from the length; no level is stored by any cell. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Counter
set_option Elab.async false
variable {Q : Type}

def level (s : Two.Config Q) := (max s.x s.y).log2
def compact (s : Two.Config Q) := encode s (level s)

theorem fits_compact (s : Two.Config Q) : Fits s (level s) := by
  have a : max s.x s.y<width (level s) := Nat.lt_log2_self
  unfold Fits;omega

theorem length (s : Two.Config Q) (k : Nat) : (encode s k).length=width k := by
  rw [encode,pack,Index.array_length]

theorem linear (s : Two.Config Q) : (compact s).length≤2*max 1 (max s.x s.y) := by
  rw [compact,length,width,level,Nat.pow_succ]
  by_cases h : max s.x s.y=0
  · simp [h]
  have := Nat.log2_self_le h
  omega

theorem compact_correct (p : Program Q) (s : Two.Config Q) :
    Safe (controller p) (compact s) ∧
    (Halts (Track.step (controller p)) (·=[]) (compact s) ↔
      Halts (Two.step p) (Two.stopped p) s) :=
  simulation _ _ _ (fits_compact s)

def read (w : List (Cell Q)) : Option (Two.Config Q) :=
  w.head?.map fun c =>
    ⟨c.pc,Index.reverse w.length.log2 (w.findIdx Cell.x),
      Index.reverse w.length.log2 (w.findIdx Cell.y)⟩

theorem atCell (s : Two.Config Q) (k i : Nat) (l : i<(encode s k).length) :
    (encode s k)[i]=origin s k i := by
  unfold encode pack Index.array
  rw [List.getElem_map,List.getElem_range]

private theorem find (s : Two.Config Q) (k x : Nat) (f : Cell Q → Bool)
    (e : ∀i,f (origin s k i)=label k x i) :
    (encode s k).findIdx f=address k x := by
  apply (List.findIdx_eq (by rw [length];exact Index.fit _ _)).mpr
  constructor
  · rw [atCell,e,label,decide_eq_true rfl]
  intro j h
  rw [atCell,e,label,decide_eq_false (Nat.ne_of_lt h)]

theorem decode_config (s : Two.Config Q) (k : Nat) (h : Fits s k) :
    read (encode s k)=some s := by
  have a : 0<(encode s k).length := by rw [length];exact positive k
  rw [read,List.head?_eq_getElem?]
  rw [List.getElem?_eq_getElem a,atCell,find s k s.x Cell.x (fun _ => rfl),
    find s k s.y Cell.y (fun _ => rfl),length,width,Nat.log2_two_pow,
    address,address,Index.involution _ _ h.1,Index.involution _ _ h.2]
  rfl

theorem read_compact (s : Two.Config Q) : read (compact s)=some s :=
  decode_config _ _ (fits_compact s)

theorem successor (p : Program Q) (s : Two.Config Q) (k : Nat)
    (e : Fits s k) (l : ¬Two.stopped p s) :
    read (iterateSource (Track.step (controller p)) (encode s k) (duration p s k))=
      some (Two.step p s) := by
  rw [(instruction p s k e l).2,decode_config _ _ (nextFits p s k e)]

end Rule30.DoubleRelay.Bobbin.Weave.Counter
