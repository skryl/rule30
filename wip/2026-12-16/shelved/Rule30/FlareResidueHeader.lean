import Rule30.FlareResidueStep

namespace Rule30.TagResidue

/-! The header of a genuine visit is enough to read the current
instruction, irrespective of the length or contents of the stored queue. -/
variable {p : CTS.Program} {s y : State p} {q r : Fin p.size} {xs ys : Tape p}
variable {i j k t n : Nat}

structure Header (p : CTS.Program) where
  write : Fin p.size
  high : Option (Fin p.size)
deriving DecidableEq, Repr

def head (s : State p) : Header p := ⟨s.write,s.ones.head?⟩
def key : Option (Fin p.size) → Nat
  | none => 0
  | some a => 1+a.val

def label (h : Header p) :=
  (if h.high.isNone then 1 else 3)+4*(h.write.val+base p*key h.high)

theorem keyBound (x : Option (Fin p.size)) : key x < base p := by
  cases x with
  | none => have := big p;exact Nat.lt_of_lt_of_le (by decide : 0<2) this
  | some a => have := slot a;rw [key];omega

theorem keyInj (a b : Option (Fin p.size)) (e : key a=key b) : a=b := by
  cases a <;> cases b <;> simp only [key,Nat.add_left_cancel_iff,Fin.val_inj] at e <;>
    first | rfl | rw [e] | omega

theorem labelInj {a b : Header p} (e : label a=label b) : a=b := by
  have l : a.write.val+base p*key a.high=b.write.val+base p*key b.high := by
    unfold label at e
    split at e <;> split at e <;> omega
  have h := splitDigit l
  have z := keyInj a.high b.high h.2
  cases a;cases b
  exact Header.mk.injEq .. |>.mpr ⟨h.1,z⟩


def bandSize (p : CTS.Program) := 4*(base p*base p)
def bandEnd (p : CTS.Program) (k : Nat) := rank p k+2+(width p+width p)

theorem lengthCode (p : CTS.Program) (k : Nat) :
    2^(bandEnd p k)=base p^k*bandSize p := by
  rw [bandEnd,Nat.add_assoc,Nat.pow_add,place,Nat.pow_add,Nat.pow_add]
  rfl

theorem labelLt (a : Header p) : label a < bandSize p := by
  have f := Nat.mul_le_mul_left (base p) (keyBound a.high)
  rw [Nat.mul_succ] at f
  have := slot a.write
  unfold label bandSize
  split <;> omega

theorem marked (s : State p) : size s%bandSize p=label (head s) := by
  suffices ∃ j, size s=label (head s)+bandSize p*j by
    obtain ⟨j,h⟩ := this
    rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (labelLt _)]
  rcases s with ⟨q,_|⟨r,xs⟩⟩
  · refine ⟨1,?_⟩
    change 1+4*(q.val+base p)+4*base p*(base p-1)=1+4*(q.val+base p*0)+bandSize p*1
    have f := congrArg (fun n=>4*base p*n) (Nat.add_sub_of_le (show 1≤base p by have := big p;omega))
    dsimp only at f
    rw [Nat.mul_add,Nat.mul_one] at f
    unfold bandSize
    rw [←Nat.mul_assoc];omega
  refine ⟨digits xs,?_⟩
  rw [readSize]
  change 3+4*(q.val+base p)+4*base p*r.val+_=3+4*(q.val+base p*(1+r.val))+bandSize p*digits xs
  simp only [bandSize,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc];omega


def stamp (k : Nat) (h : Header p) := base p^k * label h

theorem extract (k : Nat) (s : State p) (a : Header p) :
    age k s%2^(bandEnd p k)=stamp k a%2^(bandEnd p k) ↔ head s=a := by
  rw [age,stamp,lengthCode,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,
    marked,Nat.mod_eq_of_lt (labelLt a)]
  have f : 0<base p^k := Nat.pow_pos (by have := big p;omega)
  exact ⟨fun h=>labelInj (Nat.eq_of_mul_eq_mul_left f h),fun h=>by rw [h]⟩

theorem oddLabel (a : Header p) : label a%2=1 := by
  unfold label
  split <;> omega

theorem oddSize (s : State p) : size s%2=1 := by
  rw [unpack]
  split <;> omega

theorem sameLow (k : Nat) (s : State p) (a : Header p) :
    age k s%2^(rank p k+1)=stamp k a%2^(rank p k+1) := by
  rw [age,stamp,Nat.pow_succ,place,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,
    oddSize,oddLabel]

theorem isEmpty (k : Nat) (s : State p) :
    age k s%2^(rank p k+2)=base p^k%2^(rank p k+2) ↔ s.ones=[] := by
  rw [age,Nat.pow_add,place,show 2^2=4 by decide,Nat.mul_mod_mul_left]
  have g : 0<base p^k := Nat.pow_pos (by have := big p;omega)
  rw [Nat.mod_eq_of_lt (by omega : base p^k<base p^k*4)]
  suffices size s%4=1 ↔ s.ones=[] by
    rw [←this]
    constructor
    · intro e

      exact Nat.eq_of_mul_eq_mul_left g (e.trans (Nat.mul_one _).symm)
    intro e;rw [e,Nat.mul_one]
  rw [unpack]
  split <;> simp_all


end Rule30.TagResidue
