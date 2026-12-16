import Rule30.PentaVeilRun

/-! A compact external clock. Each occupied slot uses one bit of
the strobe number. The moving head rank k and the first unused rank e
are external integers. The reader is supplied with the input length
and the cyclic table. It does not carry the tape. -/
namespace Rule30.Penta.Needle
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

/-- The first argument is a strobe number, the second a moving rank. -/
abbrev View := Nat → Nat → Bool
abbrev Key := Nat → Bool

def Counts (A : View) (n : Nat) :=
  ∀i<n,∀t,2^(i+1) ∣ t → A t i=A 0 i ∧ A (t+2^i) i=(!A 0 i)
def Loaded (A : View) (w : Word) := ∀i,∀h : i<w.length,A 0 i=w[i]

structure Stamp where
  extent : Nat
  date : Nat
  deriving DecidableEq

def pack (M : Key) (k : Nat) : Word → Nat
  | [] => 0
  | b::w => (if b=M k then 0 else 2^k)+pack M (k+1) w

def base (k e : Nat) := 2*k*2^e
def due (k e : Nat) := (2*k+1)*2^e
def book (M : Key) (k : Nat) (w : Word) : Stamp :=
  ⟨k+w.length,base k (k+w.length)+pack M k w⟩

def head (A : View) (k : Nat) (z : Stamp) := A z.date k
def write (p : CTS.Program) (A : View) (k : Nat) (z : Stamp) :=
  Veil.issue p k (head A k z)
def keep (k : Nat) (z : Stamp) :=
  let r := z.date-base k z.extent
  r-r%2^(k+1)
def advance (p : CTS.Program) (A : View) (k : Nat) (z : Stamp) : Stamp :=
  let v := write p A k z
  let e := z.extent+v.length
  ⟨e,base (k+1) e+(keep k z+pack (A (due k e)) z.extent v)⟩
def walk (p : CTS.Program) (A : View) (m : Nat) : Nat → Stamp
  | 0 => ⟨m,0⟩
  | k+1 => advance p A k (walk p A m k)

theorem smaller {A : View} {n m : Nat} (h : Counts A n) (l : m≤n) :
    Counts A m := fun i f => h i (Nat.lt_of_lt_of_le f l)

theorem compact (M : Key) (k : Nat) (w : Word) :
    2^k ∣ pack M k w ∧ pack M k w+2^k≤2^(k+w.length) := by
  induction w generalizing k with
  | nil => simp [pack]
  | cons b w ih =>
    obtain ⟨a,v⟩ := ih (k+1)
    have f := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) a
    rw [pack,List.length_cons,show k+(w.length+1)=k+1+w.length by omega]
    rw [Nat.pow_succ] at v
    split
    · exact ⟨by simpa using f,by omega⟩
    exact ⟨Nat.dvd_add (Nat.dvd_refl _) f,by omega⟩

theorem pack_append (M : Key) (k : Nat) (w v : Word) :
    pack M k (w++v)=pack M k w+pack M (k+w.length) v := by
  induction w generalizing k with
  | nil => simp [pack]
  | cons b w ih =>
    rw [List.cons_append,pack,ih,pack,List.length_cons,
      show k+(w.length+1)=k+1+w.length by omega];omega

theorem pack_eq {M N : Key} (k : Nat) (w : Word)
    (h : ∀i,k≤i → i<k+w.length → M i=N i) : pack M k w=pack N k w := by
  induction w generalizing k with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons] at h
    rw [pack,pack,h k (by omega) (by omega),
      ih (k+1) (fun i l v => h i (by omega) (by omega))]

end Rule30.Penta.Needle
