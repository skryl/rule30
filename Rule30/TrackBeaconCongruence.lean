import Rule30.TrackBeaconShape

/-! For each desired modulus, the first input counter has a
single eventual period that works for all second counters, program
sizes, entry labels and instruction tables. -/
namespace Rule30.TrackBeacon.Residue
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass
set_option Elab.async false

def Uniform (d : Scheme) :=
  ∀m,0<m → ∃a l,0<l ∧ ∀n p i z x y,a≤x → a≤y → x%l=y%l →
    d.date n p ⟨i,x,z⟩%m=d.date n p ⟨i,y,z⟩%m

theorem model (d : Scheme) (r : Radix) (start a b : Nat)
    (factor : ∀n p s,d.date n p s=b+a*r.apply (rowWord (Universal.number p s)) start) :
    Uniform d := by
  intro m h
  obtain ⟨u,p,hp,g⟩ := encoded r start h
  obtain ⟨v,l,hl,t⟩ := powers 11 p hp
  refine ⟨u+v,l,hl,?_⟩
  intro n q i z x y hx hy e
  rw [factor,factor]
  apply add rfl
  apply mul rfl
  apply g
  · exact Nat.le_trans (by omega : u≤x) (Extent.number q ⟨i,x,z⟩)
  · exact Nat.le_trans (by omega : u≤y) (Extent.number q ⟨i,y,z⟩)
  rw [Universal.number,Universal.number,Universal.pack,Universal.pack]
  have j : 11^x%p=11^y%p := t _ _ (by omega) (by omega) e
  exact mul (mul (mul (mul (mul rfl j) rfl) rfl) rfl) rfl

def marks : Radix := ⟨fun b => 2+16384*b.toNat,8⟩
def octal : Radix := ⟨fun b => 4+2*b.toNat,8⟩
def binary : Radix := ⟨fun b => 1+b.toNat,2⟩

theorem marks_code (P u : Word) :
    code P u=marks.apply u (32768*Queue.body P) := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [code,ih,Radix.apply];rfl

theorem octal_code (u : Word) : Queue.body u=octal.apply u 0 := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [Queue.body,ih,Radix.apply];rfl

theorem binary_code (u : Word) : Queue.Binary.body u=binary.apply u 0 := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [Queue.Binary.body,ih,Radix.apply];rfl

theorem beacon : Uniform Scheme.beacon := by
  apply model _ marks (32768*Queue.body Twin.Fixed.P) 1 (bias clock 0)
  intro n p s
  change age clock 0 Twin.Fixed.P (rowWord (Universal.number p s))=_
  rw [age,Nat.mul_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul,marks_code]

theorem standard : Uniform Scheme.twin := by
  let P := (Queue.panel Twin.Fixed.program).P
  apply model _ octal 0 P (P+1)
  intro n p s
  change P*Queue.launch 0 (rowWord (Universal.number p s))+1=_
  rw [Queue.formula,Nat.pow_zero,Nat.one_mul,octal_code,Nat.mul_add,Nat.mul_one]
  omega

theorem span : Uniform Scheme.twinSpan := by
  let P := (TrackSignal.Span.clock Twin.Fixed.P).P
  apply model _ binary 0 (P*2) (P*5)
  intro n p s
  change P*Queue.Binary.age 0 (rowWord (Universal.number p s))=_
  rw [Queue.Binary.age,Nat.pow_zero,Nat.one_mul,binary_code,Nat.mul_add,←Nat.mul_assoc,
    Nat.add_comm]

end Rule30.TrackBeacon.Residue
