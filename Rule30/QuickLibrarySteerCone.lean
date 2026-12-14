import Rule30.Packet
import Rule30.CenterMasks

/-!
Check a finite prefix against every extension of its right edge in
parallel. Lane u represents extension u. All computations here reduce
in the Lean kernel.
-/
namespace Rule30.Quick.Seven.Library.Steer.Cone
open Packet Plan.Packed

private def columns (L : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => join L k (columns L f k) (f k)

private theorem column {n L i u : Nat} {f : Nat → Nat} (hu : u<L) (hi : i<n) :
    bit L (columns L f n) i u=(f i).testBit u := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [columns]
    by_cases e : i<n
    · rw [join_left hu e]
      exact ih e
    rw [show i=n by omega,join_right (Nat.le_refl n),Nat.sub_self]
    simp [bit]

private def fixed (L a i : Nat) := if a.testBit i then ones L else 0

private theorem constant {L u : Nat} (a i : Nat) (hu : u<L) :
    (fixed L a i).testBit u=a.testBit i := by
  cases e : a.testBit i <;> simp [fixed,e,hu]

private def cube (d n a : Nat) :=
  columns (2^d) (fun i => if i<n then fixed (2^d) a i
    else Center.Masks.zeroes d (i-n) ^^^ ones (2^d)) (n+d)

private def passes (L z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => passes L (update L z) t

private theorem lanes {x : Row} {j : Int} {n L z u : Nat}
    (h : ∀ i<n, bit L z i u=x (j+i)) {t : Nat} :
    ∀ i, i+2*t<n → bit L (passes L z t) i u=run x t (j+t+i) := by
  induction t generalizing x j n z with
  | zero => simpa [passes,run] using h
  | succ t ih =>
    have start : ∀ i<n-2, bit L (update L z) i u=step x (j+1+i) := by
      intro i hi
      rw [update_bit,h _ (by omega),h _ (by omega),h _ (by omega),step]
      congr 2 <;> omega
    intro i hi
    rw [passes,ih start i (by omega),show t+1=1+t by omega,run_add,
      show j+↑(1+t)+↑i=j+1+↑t+↑i by omega]
    rfl

def test (n a t m : Nat) :=
  let d := m+2*t-n
  let L := 2^d
  (passes L (cube d n a) t &&& ones (L*m)) ==
  (columns L (fixed L (evolve a t)) m &&& ones (L*m))

private theorem setup {n a : Nat} {x : Row} {j : Int} (h : Has x j n a) (d : Nat) :
    ∃ u<2^d, ∀ i<n+d, bit (2^d) (cube d n a) i u=x (j+i) := by
  let more (k : Nat) := x (j+n+k)
  let u := pack more d
  have hu : u<2^d := pack_lt more d
  have start : ∀ i<n+d, bit (2^d) (cube d n a) i u=x (j+i) := by
    intro i hi
    rw [cube,column hu hi]
    split
    · rename_i l
      rw [constant _ _ hu,h _ l]
    · rename_i l
      have b : i-n<d := by omega
      rw [Nat.testBit_xor,Center.Masks.zeroes_bit b hu,ones_bit,decide_eq_true hu]
      simp [u,pack_bit,b,more,show j+↑n+↑(i-n)=j+↑i by omega]
  exact ⟨u,hu,start⟩

theorem sound {n a t m : Nat} {x : Row} {j : Int} (h : Has x j n a)
    (ok : test n a t m=true) : Has (run x t) (j+t) m (evolve a t) := by
  let d := m+2*t-n
  obtain ⟨u,hu,start⟩ := setup h d
  intro i hi
  have hit := congrArg (fun z => Nat.testBit z (2^d*i+u)) (beq_iff_eq.mp ok)
  have fits : 2^d*i+u<2^d*m := by
    have h := Nat.mul_le_mul_left (2^d) hi
    rw [Nat.mul_succ] at h
    omega
  change (passes (2^d) (cube d n a) t &&& ones (2^d*m)).testBit (2^d*i+u)=
    (columns (2^d) (fixed (2^d) (evolve a t)) m &&& ones (2^d*m)).testBit (2^d*i+u) at hit
  simp only [Nat.testBit_and,ones_bit,decide_eq_true fits,Bool.and_true] at hit
  have eq : bit (2^d) (passes (2^d) (cube d n a) t) i u=
      bit (2^d) (columns (2^d) (fixed (2^d) (evolve a t)) m) i u := hit
  rw [column hu hi,constant _ _ hu,lanes start i (by unfold d;omega)] at eq
  exact eq.symm

/- A branch can have several valid outputs. Require every extension
   to agree with at least one of the target words on the full window. -/
private def matchMask (L z a : Nat) : Nat → Nat
  | 0 => ones L
  | k+1 =>
    let part := z >>> (L*k)
    matchMask L z a k &&& (if a.testBit k then part else part ^^^ ones L)

private theorem hit {L z a m u : Nat} (hu : u<L) (h : (matchMask L z a m).testBit u=true)
    (i : Nat) (hi : i<m) : a.testBit i=bit L z i u := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [matchMask,Nat.testBit_and,Bool.and_eq_true] at h
    by_cases top : i=m
    · subst i
      have h := h.2
      unfold bit
      cases b : a.testBit m <;> simp [b,Nat.testBit_xor,Nat.testBit_shiftRight,hu] at h ⊢ <;>
        exact h
    exact ih h.1 (by omega)

private def accepted (L z m : Nat) : List Nat → Nat
  | [] => 0
  | a::s => matchMask L z a m ||| accepted L z m s

private theorem found {L z m u : Nat} {s : List Nat} (hu : u<L)
    (h : (accepted L z m s).testBit u=true) :
    ∃ a∈s, ∀ i<m, a.testBit i=bit L z i u := by
  induction s with
  | nil => simp [accepted] at h
  | cons a s ih =>
    rw [accepted,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨a,List.mem_cons_self,hit hu h⟩
    obtain ⟨y,hy,e⟩ := ih h
    exact ⟨y,List.mem_cons_of_mem a hy,e⟩

def anyOf (n a t m : Nat) (s : List Nat) :=
  let d := m+2*t-n
  let L := 2^d
  accepted L (passes L (cube d n a) t) m s == ones L

theorem choices {n a t m : Nat} {x : Row} {j : Int} {s : List Nat} (h : Has x j n a)
    (ok : anyOf n a t m s=true) : ∃ b∈s, Has (run x t) (j+t) m b := by
  let d := m+2*t-n
  obtain ⟨u,hu,start⟩ := setup h d
  have table : accepted (2^d) (passes (2^d) (cube d n a) t) m s=ones (2^d) :=
    beq_iff_eq.mp ok
  obtain ⟨b,hb,v⟩ := found (s:=s) (z:=passes (2^d) (cube d n a) t) (m:=m)
    hu (by rw [table,ones_bit,decide_eq_true hu])
  exact ⟨b,hb,fun i hi => (v i hi).trans (lanes start i (by unfold d;omega))⟩

/- Each alternative can have a different length. This lets a small number
of control symbols use adjacent bits without expanding every branch. -/
private def variableMask (L z m : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (k,a)::s => matchMask L z a (min k m) ||| variableMask L z m s

private theorem selected {L z m u : Nat} {s : List (Nat × Nat)} (hu : u<L)
    (h : (variableMask L z m s).testBit u=true) :
    ∃ p∈s, ∀ i<min p.1 m, p.2.testBit i=bit L z i u := by
  induction s with
  | nil => simp [variableMask] at h
  | cons p s ih =>
    rw [variableMask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨p,List.mem_cons_self,hit hu h⟩
    obtain ⟨q,hq,e⟩ := ih h
    exact ⟨q,List.mem_cons_of_mem p hq,e⟩

def variableTest (n a t m : Nat) (s : List (Nat × Nat)) :=
  let d := m+2*t-n
  let L := 2^d
  variableMask L (passes L (cube d n a) t) m s == ones L

theorem variableChoices {n a t m : Nat} {x : Row} {j : Int} {s : List (Nat × Nat)}
    (h : Has x j n a) (ok : variableTest n a t m s=true) :
    ∃ p∈s, Has (run x t) (j+t) (min p.1 m) p.2 := by
  let d := m+2*t-n
  obtain ⟨u,hu,start⟩ := setup h d
  have table : variableMask (2^d) (passes (2^d) (cube d n a) t) m s=ones (2^d) :=
    beq_iff_eq.mp ok
  obtain ⟨p,hp,v⟩ := selected (s:=s) (z:=passes (2^d) (cube d n a) t) (m:=m)
    hu (by rw [table,ones_bit,decide_eq_true hu])
  exact ⟨p,hp,fun i hi => (v i hi).trans (lanes start i (by unfold d;omega))⟩

end Rule30.Quick.Seven.Library.Steer.Cone
