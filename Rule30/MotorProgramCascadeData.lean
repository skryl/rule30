import Rule30.MotorProgramControl

/-!
A programmed binary function and an independent memory bit share one
controller. The 25-cell field has three literal inputs in fixed positions
and 22 positions available for each program.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program.Cascade
open Plan.Packed

set_option exponentiation.threshold 1024

abbrev Table := Fin 16
abbrev Pair := Fin 4

/-- Program bits exclude offsets 8, 16 and 19. -/
def code (m : Table) :=
  [23712,2552458,4521120,19278486,17057430,291466,19285654,18234446,
   1375392,14840458,4459158,31852182,18070,31726230,1066646,521][m.val]'m.isLt

def field (m : Table) (j : Pair) (c : Bool) :=
  code m + 2^8*c.toNat + 2^16*(j.val%2) + 2^19*(j.val/2)

def input (m : Table) (j : Pair) (c : Bool) (u : Nat) :=
  constant + 2^148*field m j c + 2^737*u

def launch (m : Table) (j : Pair) (c : Bool) (u : Nat) := start 19 (input m j c u)

def value (m : Table) (j : Pair) (e : Bool) := m.val.testBit j.val ^^ e

def result (m : Table) (j : Pair) (c e : Bool) := value m j e && c

theorem literals : ∀ (m : Table) (j : Pair) (c : Bool),
    let w := field m j c
    w < 2^25 ∧ w.testBit 8=c ∧ w.testBit 16=j.val.testBit 0 ∧
      w.testBit 19=j.val.testBit 1 ∧
      w=code m ||| (c.toNat <<< 8) ||| ((j.val%2) <<< 16) ||| ((j.val/2) <<< 19) := by
  decide +kernel

theorem encoding (m : Table) (j : Pair) (c : Bool) (u : Nat) :
    let x := launch m j c u
    x 275=j.val.testBit 0 ∧ x 278=j.val.testBit 1 ∧ x 267=c ∧
    (∀ i : Nat, i<25 → x (259+↑i)=(field m j c).testBit i) ∧
    (∀ i : Nat, x (848+↑i)=u.testBit i) := by
  obtain ⟨bound,a,b,d,_⟩ := literals m j c
  have e : (input m j c u >>> 148)%2^25=field m j c%2^25 := by
    rw [Nat.shiftRight_eq_div_pow]
    unfold input constant
    omega
  have low (i : Nat) (lt : i<25) :
      launch m j c u (259+↑i)=(field m j c).testBit i := by
    rw [launch,show (259:Int)+↑i=19+92+↑(148+i:Nat) by omega,literal,
      ←Nat.testBit_shiftRight,mod_bits e lt]
  refine ⟨(low 16 (by decide)).trans b,(low 19 (by decide)).trans d,
    (low 8 (by decide)).trans a,low,?_⟩
  intro i
  have q : input m j c u >>> 737=u := by
    rw [Nat.shiftRight_eq_div_pow]
    unfold input constant
    omega
  rw [launch,show (848:Int)+↑i=19+92+↑(737+i:Nat) by omega,literal,
    ←Nat.testBit_shiftRight,q]

/-- One lane per program, ordered input and third bit. The upper 128
lanes duplicate the lower half. Diagnostics use a separate run. -/
def slot (m : Table) (j : Pair) (c : Bool) : Mask :=
  ⟨m.val*8 + j.val*2 + c.toNat,by cases c <;> simp <;> omega⟩

def tableAt (i : Nat) : Table := ⟨i/8%16,by omega⟩
def pairAt (i : Nat) : Pair := ⟨i/2%4,by omega⟩
def cellAt (i : Nat) := i.testBit 0

private theorem inverse : ∀ (m : Table) (j : Pair) (c : Bool),
    let i := (slot m j c).val
    tableAt i=m ∧ pairAt i=j ∧ cellAt i=c := by decide +kernel

def across (f : Table → Pair → Bool → Bool) :=
  pack (fun i => f (tableAt i) (pairAt i) (cellAt i)) 256

theorem across_bit (m : Table) (j : Pair) (c : Bool)
    (f : Table → Pair → Bool → Bool) :
    (across f).testBit (slot m j c).val=f m j c := by
  obtain ⟨a,b,d⟩ := inverse m j c
  rw [across,pack_bit,decide_eq_true (slot m j c).isLt,Bool.true_and,a,b,d]

def columns : Nat → Nat
  | 0 => 0
  | i+1 => join 256 i (columns i) (across (fun m j c => (field m j c).testBit i))

def stamp :=
  join 256 210 (solid (load constant) 210)
    (join 256 25 (columns 25) (solid 0 564))

private theorem columns_bit (m : Table) (j : Pair) (c : Bool)
    {n i : Nat} (hi : i<n) :
    bit 256 (columns n) i (slot m j c).val=(field m j c).testBit i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [columns]
    by_cases lt : i<n
    · rw [join_left (slot m j c).isLt lt,ih lt]
    rw [show i=n by omega,join_right (by omega),Nat.sub_self]
    simpa [bit] using across_bit m j c (fun m j c => (field m j c).testBit n)

theorem initial (m : Table) (j : Pair) (c : Bool) (u : Nat) :
    Fits (slot m j c) 799 stamp (load (input m j c u)) := by
  have bound := (literals m j c).1
  have low : load (input m j c u)%2^210=load constant%2^210 := by
    unfold input load
    omega
  have mid : (load (input m j c u) >>> 210)%2^25=field m j c%2^25 := by
    rw [Nat.shiftRight_eq_div_pow]
    unfold load input constant frame fixed
    omega
  have high : (load (input m j c u) >>> 235)%2^564=0%2^564 := by
    rw [Nat.shiftRight_eq_div_pow]
    unfold load input constant frame fixed
    omega
  intro i hi
  rw [stamp]
  by_cases l : i<210
  · rw [join_left (slot m j c).isLt l,solid_bit _ l,mod_bits low l]
  rw [join_right (by omega)]
  by_cases k : i<235
  · have lt : i-210<25 := by omega
    have e := mod_bits mid lt
    rw [Nat.testBit_shiftRight,show 210+(i-210)=i by omega] at e
    rw [join_left (slot m j c).isLt lt,columns_bit _ _ _ lt,e]
  have lt : i-235<564 := by omega
  have e := mod_bits high lt
  rw [Nat.testBit_shiftRight,show 235+(i-235)=i by omega] at e
  rw [join_right (by omega),show i-210-25=i-235 by omega,solid_bit _ lt,e]

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program.Cascade
