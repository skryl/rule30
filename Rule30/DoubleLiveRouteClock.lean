import Rule30.DoubleLiveRouteSwitched

/-!
A one-bit auxiliary channel can carry arbitrary finite control.
Each record has length m+5 and starts with 11. Its only other high
bit stores the phase at the start of the previous record in unary.
The next complete record always determines the current phase, even
for non-injective transition functions. Only a bounded window is read.
-/
namespace Rule30.Double.Live.Route.Clock

variable {m : Nat}
abbrev Phase (m : Nat) := Fin (m+1)

def span (m : Nat) := m+5

variable (next : Phase m → Phase m) (q : Phase m)

/-- Record through the last Y depth plus two full records. -/
def stream (y : Nat) : Train := fun t =>
  let r := t%span m
  let start := t-r-span m
  decide (t≤y+2*span m ∧ (r<2 ∨ r=3+(iterateSource next q start).val))

/-- Last set bit through k. The default is zero. -/
private def seek (a : Train) : Nat → Nat
  | 0 => 0
  | k+1 => if a (k+1) then k+1 else seek a k

private theorem bounded (a : Train) (k : Nat) : seek a k≤k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [seek];split <;> omega

private theorem pinpoint (a : Train) (k i : Nat) (l : i≤k)
    (h : ∀ j≤k, a j=true ↔ j=i) : seek a k=i := by
  induction k with
  | zero => rw [seek];omega
  | succ k ih =>
    rw [seek]
    split
    · exact (h _ (by omega)).mp ‹_›
    have g : k+1≠i := fun e => ‹a (k+1)≠true› ((h _ (by omega)).mpr e)
    exact ih (by omega) fun j u => h j (by omega)

private theorem same_seek (a d : Train) (k : Nat)
    (e : ∀ i≤k, a i=d i) : seek a k=seek d k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [seek,seek,e _ (by omega),ih (fun i l => e i (by omega))]

private def gap (m : Nat) (a : Train) :=
  seek (fun i => a (1+i) && a (1+i+1)) (span m-1)

private def value (m : Nat) (a : Train) (d : Nat) : Phase m :=
  ⟨seek (fun i => a (1+d+(3+i))) m,Nat.lt_succ_of_le (bounded _ _)⟩

def decode (a : Train) : Phase m :=
  let d := gap m a
  iterateSource next (value m a d) (span m-1-d)

theorem local_decode (a b : Train) (e : ∀ i≤2*span m, a i=b i) :
    decode next a=decode next b := by
  have g : gap m a=gap m b := by
    apply same_seek
    intro i l
    rw [e _ (by unfold span at *;omega),e _ (by unfold span at *;omega)]
  have l : gap m b≤span m-1 := bounded _ _
  have f : value m a (gap m b)=value m b (gap m b) := by
    apply Fin.ext
    simp only [value]
    apply same_seek
    exact fun i u => e _ (by unfold span at *;omega)
  simp only [decode,g,f]

private theorem positive (m : Nat) : 0<span m := by unfold span;omega

private theorem increment (t : Nat) (h : t%span m+1<span m) :
    (t+1)%span m=t%span m+1 := by
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]

private theorem pair (y t : Nat) (l : t+1≤y+2*span m) :
    (stream next q y t && stream next q y (t+1))=true ↔ t%span m=0 := by
  simp only [Bool.and_eq_true,stream,decide_eq_true_eq]
  have b : 4<span m := by unfold span;omega
  constructor
  · rintro ⟨⟨_,h⟩,_,g⟩
    have u : t%span m+1<span m := by
      have a := (iterateSource next q (t-t%span m-span m)).isLt
      unfold Phase at a
      unfold span at *
      omega
    rw [increment t u,show t+1-(t%span m+1)=t-t%span m by omega] at g
    omega
  intro e
  rw [increment t (by omega),e]
  omega

private theorem align (n i : Nat) (l : i<span m) :
    (n+(1+i))%span m=0 ↔ i=span m-1-n%span m := by
  have a := Nat.mod_lt n (positive m)
  rw [← Nat.mod_add_mod]
  by_cases g : n%span m+(1+i)<span m
  · rw [Nat.mod_eq_of_lt g];omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

private theorem marker (n y : Nat) (a : n≤y) :
    gap m (drop (stream next q y) n)=span m-1-n%span m := by
  apply pinpoint _ _ _ (by omega)
  intro i l
  have u := positive m
  simp only [drop]
  rw [← Nat.add_assoc n (1+i) 1,pair next q y _ (by omega)]
  exact align (m:=m) n i (by omega)

private theorem data (n y : Nat) (a : n≤y) :
    value m (drop (stream next q y) n) (span m-1-n%span m)=
      iterateSource next q (n-n%span m) := by
  let d := span m-1-n%span m
  let t := n+(1+d)
  have b := Nat.mod_lt n (positive m)
  have c := Nat.mod_le n (span m)
  have j : t%span m=0 := (align n d (by unfold d;omega)).mpr rfl
  apply Fin.ext
  simp only [value]
  apply pinpoint _ _ _ (by exact Nat.le_of_lt_succ (Fin.isLt _))
  intro i l
  have r : (t+(3+i))%span m=3+i := by
    rw [← Nat.mod_add_mod,j,Nat.zero_add,Nat.mod_eq_of_lt (by unfold span;omega)]
  have s : t+(3+i)-(3+i)-span m=n-n%span m := by unfold t d;omega
  have u : t+(3+i)≤y+2*span m := by unfold t d;unfold span at *;omega
  change stream next q y (n+(1+d+(3+i)))=true ↔ _
  rw [← Nat.add_assoc]
  change stream next q y (t+(3+i))=true ↔ _
  simp only [stream,decide_eq_true_eq,r,s]
  omega

private theorem more {α : Type} (f : α → α) (s : α) (i j : Nat) :
    iterateSource f (iterateSource f s i) j=iterateSource f s (i+j) := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih =>
    rw [iterateSource,Nat.succ_add,ih];rfl

/-- Exact current finite control at every active depth. -/
theorem correct (n y : Nat) (a : n≤y) :
    decode next (drop (stream next q y) n)=iterateSource next q n := by
  have b := Nat.mod_lt n (positive m)
  have c := Nat.mod_le n (span m)
  simp only [decode,marker next q n y a,data next q n y a,more]
  congr 1
  omega

end Rule30.Double.Live.Route.Clock
