import Rule30.WatchHeadGaugeDiagnostic

/-! Raw finite-patch factorization. For lengths divisible by fifteen,
a common suffix after the isolated control bit has the very same
physical cells at every preceding block count. -/
namespace Rule30.HeadGauge
open Packet Plan.Packed Ruler HeadChip

theorem read_phase (i p r : Nat) (s : Tape) (e : p%15=r%15) :
    read s p i=read s r i := by
  induction i using Nat.strongRecOn generalizing p r s with
  | ind i ih =>
    rw [HeadChip.read.eq_def s p i,HeadChip.read.eq_def s r i]
    split
    · rw [Card.samePhase _ e]
    exact ih _ (by have := (s 0).widths;omega) _ _ _ (by omega)

theorem read_same (s t : Tape) (c : Card) (p i : Nat)
    (h : c.width≤i → read s (p+c.shift) (i-c.width)=read t (p+c.shift) (i-c.width)) :
    read (put c s) p i=read (put c t) p i := by
  rw [HeadChip.read.eq_def (put c s) p i,HeadChip.read.eq_def (put c t) p i]
  change (if i<c.width then (c.field p).testBit (c.width-1-i)
    else read s (p+c.shift) (i-c.width))=
    (if i<c.width then (c.field p).testBit (c.width-1-i)
    else read t (p+c.shift) (i-c.width))
  split
  · rfl
  exact h (by omega)

theorem read_prefix (a : Program) (s t : Tape) (p i : Nat) (h : i<962*a.length) :
    read (load a s) p i=read (load a t) p i := by
  induction a generalizing p i with
  | nil => simp at h
  | cons u a ih =>
    rw [List.length_cons] at h
    rw [load,load,Job.build,Job.build]
    apply read_same;intro w
    apply read_same;intro x
    apply read_same;intro y
    apply read_same;intro z
    apply ih
    simp [Card.width] at w x y z ⊢
    omega

def patch (i j : Nat) :=
  let n := 15*i
  let m := 15*j
  List.ofFn fun k : Fin (width (close (serial n m))+5) =>
    seed n m (4-↑k.val)

def high (i : Nat) :=
  List.ofFn fun k : Fin (5+14430*i) => seed (15*i) 0 (4-↑k.val)

def low (j : Nat) :=
  List.ofFn fun k : Fin (width (close (serial 0 (15*j)))) => seed 0 (15*j) (-1-↑k.val)

theorem lengths (i j : Nat) :
    width (close (serial (15*i) (15*j)))=14430*i+14430*j+4953 := by
  simp only [width,pad,serial,close,List.length_append,List.length_cons,List.length_nil,
    train,List.length_replicate]
  omega

theorem seed_eq (n m : Nat) : seed n m=input false (load (close (serial n m)) blank) := by
  rw [seed,machine,realization,encoded]
  rfl

theorem high_eq (n m : Nat) (r : Int) (h : -(962*(n:Int))≤r) : seed n m r=seed n 0 r := by
  rw [seed_eq,seed_eq,input,input]
  split
  · rw [serial,serial,close,close,List.append_assoc,List.append_assoc,load_append (train n),load_append (train n)]
    apply read_prefix
    simp [train]
    omega
  rfl

theorem low_eq (i m k : Nat) :
    seed (15*i) m (-1-↑(14430*i+k:Nat))=seed 0 m (-1-↑k) := by
  have u : close (serial (15*i) m)=train (15*i)++close (serial 0 m) := by
    simp [close,serial,train]
  rw [seed_eq,seed_eq,u,load_append,input,input,if_pos (by omega),if_pos (by omega),
    show (-1-(-1-↑(14430*i+k:Nat)):Int).toNat=962*(train (15*i)).length+k by
      simp [train];omega,
    show (-1-(-1-↑k):Int).toNat=k by omega,read_load]
  apply read_phase
  simp [train]
  omega

theorem independent (i j : Nat) : patch i j=high i++low j := by
  apply List.ext_getElem
  · have z := lengths 0 j
    simp only [Nat.mul_zero] at z
    simp only [patch,high,low,List.length_append,List.length_ofFn,lengths,z]
    omega
  intro k hk _
  by_cases f : k<(high i).length
  · rw [List.getElem_append_left f]
    simp only [patch,high,List.getElem_ofFn]
    apply high_eq
    simp only [high,List.length_ofFn] at f
    omega
  rw [List.getElem_append_right (by omega)]
  simp only [high,List.length_ofFn] at f
  simp only [patch,low,high,List.getElem_ofFn,List.length_ofFn]
  rw [show (4:Int)-↑k= -1-↑(14430*i+(k-(5+14430*i)):Nat) by omega,low_eq]

/-- Reading the actual cells in descending site order requires
infinitely many different states on initial prefixes alone. -/
theorem nonregular {S : Type} (s : S) (δ : S → Bool → S) (done : S → Bool)
    (ok : ∀ i j,done ((patch i j).foldl δ s)=true ↔
      ∃ t,lamp (seed (15*i) (15*j)) t) :
    ∃ f : Nat → S,∀ i j,f i=f j → i=j := by
  let f := fun i => (high i).foldl δ s
  have answer (i j : Nat) : done ((low j).foldl δ (f i))=true ↔ i≤j := by
    have a := ok i j
    rw [independent,List.foldl_append,threshold] at a
    unfold f
    rw [a]
    omega
  refine ⟨f,fun i j e => ?_⟩
  have a := (answer i i).mpr (Nat.le_refl _)
  have b := (answer j j).mpr (Nat.le_refl _)
  rw [e] at a
  rw [←e] at b
  exact Nat.le_antisymm ((answer i j).mp b) ((answer j i).mp a)

end Rule30.HeadGauge
