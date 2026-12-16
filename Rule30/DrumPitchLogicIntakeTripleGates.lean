import Rule30.DrumPitchLogicIntakeTriple

/-! Every three-input Boolean truth table can be read in one fixed
physical column. The same 256 tables can be read on one simultaneous
strip. Both measurements are on the ordinary three-receipt row. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Triple.Gates
open Packet (evolve)
open DrumMirror.Rail (shift shifted)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

/-- A fixed column in the shrinking cone moves one index left per tick. -/
def column (z i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Plan.Packed.join 1 1 (z >>> i) (column (Plan.Packed.update 1 z) (i-1) n)

theorem vertical (z i n t : Nat) (l : t<n) (r : t≤i) :
    (column z i n).testBit t=(evolve z t).testBit (i-t) := by
  suffices Plan.Packed.bit 1 (column z i n) t 0=Plan.Packed.bit 1 (evolve z t) (i-t) 0 by simpa [Plan.Packed.bit] using this
  induction n generalizing z i t with
  | zero => omega
  | succ n ih =>
    rw [column]
    cases t with
    | zero =>
      rw [Plan.Packed.join_left (by decide) (by decide)]
      simp [Plan.Packed.bit,evolve,Nat.testBit_shiftRight]
    | succ t =>
      rw [Plan.Packed.join_right (by omega),Nat.succ_sub_one,ih _ _ _ (by omega) (by omega),evolve]
      rw [show i-1-t=i-(t+1) by omega]

theorem point (s : Pair.Source) (a c d : Bool) (tail : Row) (t i : Nat)
    (h : i+2*t<3296) :
    run (row s a c d tail) (6786+t) ((t:Int)+i-3139)=(evolve (deep a c d) t).testBit i := by
  have z := (afterSecond s a c d tail 0).data.after (m:=i+1) t (by omega) i (by omega)
  have e : stepBy (base s a c d tail) 174=shift (run (row s a c d tail) 6786) 3139 := by
    funext j;exact (physical s a c d tail j).symm
  rw [e,shifted,←run_add] at z
  exact (East.sameSite rfl (by omega)).trans z.symm

abbrev Code := Fin 256
def index (a c d : Bool) := 4*a.toNat+2*c.toNat+d.toNat

/-- Each 20-bit field packs the column time in its low ten bits
and the simultaneous strip offset in its high ten. The 16 words
have 16 fields apiece, in ascending order of the truth table. -/
def offsets (u : Code) : Nat × Nat :=
  let z : Nat := [
    0x184895dcc94b4253b49813d0d10cf748868bf92c4001c464a72e509064010e88b2cc0a28802111e6,
    0x6854a1c83903c040cc803f44480d0895436130535b831d397d1281f37943070330bd372148202814,
    0x2660b174f64844bb667e14c97be227b157fbe48e569fd15406284654e9c9545280b0e50204755cc5,
    0xc1c568a3a14547076486451b1ccb6342978c44a8790c3644e398f53acf8018ec2f4150a832024de,
    0xcb02d3d4c31d4fef85a000412448c433c0866c74534a0654b70808c2493283c455985d45a434f12d,
    0xb50b527d1d28e5e17ac0820271db226f8964b08840859ef95e0e08106838748cc278c8169561ad29,
    0x1b5a3058001198258de7296462c0300105f0ac5a062bf3b81139d26098667b80730458405a85196b,
    0x5e41d5d016898a60397c3180b19424974c71503d5fc0e5e9c8860eb0d8a90c95b0c4b84d8ab03460,
    0x2049215c1b2356878434350467041816161ff92a2b96c079e9054611003f67a21088623e6091400c,
    0x2d57a6e298b2ce30d069009c31e472114095ad8c3a02f21c370dd717907519d6f36022bf01a0e4e4,
    0x2ac52db44c0487a3bc0d188a165ebc7113eb733f2401ecd8bd7780f7550400c5b190831f43bb8c4d,
    0x1fe2e0b88d23c792906711ca37647102e1417c208a2cc108ef1586a2509f1387607cca669198a817,
    0x68050044210a4770fcb92992f49d25ac96e324bf45cb42e8d83f9053c0b003192001831c4435202a,
    0x1b0281243e0b55520cac28055384e0375412a06d2b07b1eca47f8875f02c200f1606a31aa9964078,
    0x1ba9b198644e0863dc3a0f82b62c5e30975add4bc29bb7d89b1348ff9c3501c030408412c480163e,
    0x5021a83413a3352471165c4f453cdb35c5104c911bc6f429ea620907882e181ee094578b80505d07
  ][u.val/16]!
  let n := z >>> (20*(u.val%16))
  (n &&& 1023,(n >>> 10) &&& 1023)

theorem bounds : ∀u,(offsets u).1<851 ∧ (offsets u).2<1023 := by decide +kernel

abbrev Seen (a c d : Bool) :=
  ∀u : Code,
    let e := offsets u
    let v := u.val.testBit (index a c d)
    let z := deep a c d
    (column z 2414 851).testBit e.1=v ∧ (evolve z 208).testBit (1392+e.2)=v

private theorem seen000 : Seen false false false := by decide +kernel
private theorem seen001 : Seen false false true := by decide +kernel
private theorem seen010 : Seen false true false := by decide +kernel
private theorem seen011 : Seen false true true := by decide +kernel
private theorem seen100 : Seen true false false := by decide +kernel
private theorem seen101 : Seen true false true := by decide +kernel
private theorem seen110 : Seen true true false := by decide +kernel
private theorem seen111 : Seen true true true := by decide +kernel

theorem seen (a c d : Bool) : Seen a c d := by
  cases a <;> cases c <;> cases d
  · exact seen000
  · exact seen001
  · exact seen010
  · exact seen011
  · exact seen100
  · exact seen101
  · exact seen110
  · exact seen111

theorem readings (u : Code) (s : Pair.Source) (a c d : Bool) (tail : Row) :
    let x := row s a c d tail
    let e := offsets u
    run x (6786+e.1) (-725)=u.val.testBit (index a c d) ∧
    run x 6994 (-1539+(e.2:Int))=u.val.testBit (index a c d) := by
  obtain ⟨l,h⟩ := bounds u
  obtain ⟨v,w⟩ := seen a c d u
  have t := point s a c d tail (offsets u).1 (2414-(offsets u).1) (by omega)
  have r := point s a c d tail 208 (1392+(offsets u).2) (by omega)
  rw [←vertical _ _ 851 _ l (by omega)] at t
  constructor
  · exact (East.sameSite rfl (by omega)).trans (t.trans v)
  exact (East.sameSite (by decide) (by omega)).trans (r.trans w)

def encode (p q r s w x y z : Bool) : Code :=
  ⟨(p.toNat+2*q.toNat+4*r.toNat+8*s.toNat+16*w.toNat+
    32*x.toNat+64*y.toNat+128*z.toNat)%256,by omega⟩

theorem bits : ∀p q r s w x y z a c d : Bool,
    (encode p q r s w x y z).val.testBit (index a c d)=
      if a then (if c then (if d then z else y) else (if d then x else w))
      else (if c then (if d then s else r) else (if d then q else p)) := by
  decide +kernel

/-- The time and position depend only on f. Neither depends on the
three assignments, the later program, or the free eastern continuation. -/
theorem allTables (f : Bool → Bool → Bool → Bool) :
    ∃t i : Nat,t<851 ∧ i<1023 ∧ ∀(s : Pair.Source) a c d tail,
      run (row s a c d tail) (6786+t) (-725)=f a c d ∧
      run (row s a c d tail) 6994 (-1539+(i:Int))=f a c d := by
  let u := encode (f false false false) (f false false true) (f false true false)
    (f false true true) (f true false false) (f true false true) (f true true false) (f true true true)
  obtain ⟨l,h⟩ := bounds u
  refine ⟨_,_,l,h,?_⟩
  intro s a c d tail
  have e : u.val.testBit (index a c d)=f a c d := by
    unfold u
    rw [bits]
    cases a <;> cases c <;> cases d <;> rfl
  obtain ⟨v,w⟩ := readings u s a c d tail
  exact ⟨v.trans e,w.trans e⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Triple.Gates
