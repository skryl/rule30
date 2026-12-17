import Rule30.DoublePortWide

/-!
The second digit of B is a single raw read. The second digit of C
is the XOR of two raw reads. The phase selects the B delay and
the table and phase select the two C delays. The maximum delays
are 46 and 39, within the same 64-tick command in both cases.
-/
namespace Rule30.Double.Wide
open Ruler Rotor.Front.Pair.Compass
open Four (sweep)
open Switch (Strip)
open Mask (Table lift)

def bDelay (a : Fin 16) := ((0x68a784a0e0840ae79a08000e:Nat) >>> (6*a.val)) % 64

/-- Each pair uses two six-bit fields. The row is indexed by the
two possible C translations modulo 4. See tests/python/double/test_double_port.py
for a generator and independent checks. -/
private def delays (a : Fin 16) : Nat :=
  match a.val with
  | 0 => 0x18f34f00f3674cf08f3cf20f28f44f2a714f04f60f1cf38f
  | 1 => 0x20f4cf10f6570cf6171cf58f50f04f60f14f64f18f2cf00f
  | 2 => 0x1410812414014052450010c1041105341285281345101045
  | 3 => 0x20130b0012c104128108b1813010c12cb00b28b04b1c1081
  | 4 => 0x20314d2890430cd0030492830832c320d1432c90890c300d
  | 5 => 0x0030cb5871471c758b04378760b1c300b0c304b007143583
  | 6 => 0x50d35121114d0cd20d34d51138d15718d04d1cd00d0d7391
  | 7 => 0x1010456170db65709b0411050010c1605641645601141081
  | 8 => 0x2870431072430472832471032030c70831c70c32071c3003
  | 9 => 0x10700b00710b04734b3471872870c70cb28b08b24b247087
  | 10 => 0x0413012415533811c10012c15410813411812010131013c1
  | 11 => 0x28904f1892573c910924900f10f349009149049209157309
  | 12 => 0x1051493855210490052451851891c500904514f389145109
  | 13 => 0x1c10450c11451c50410c5141085101185001081105181005
  | 14 => 0x0915db1916515d12910d141169105101b1514d11112d1011
  | _ => 0x54518d04508d1055cd00d4c504d08554d1850054cd10d5c5

private def pair (a : Fin 16) (i j : Fin 4) : Nat × Nat :=
  let x := delays a >>> (12*(4*i.val+j.val))
  (x%64,(x >>> 6)%64)

private def residue (m : Table) (a : Fin 16) (p : Bool) : Fin 4 :=
  ⟨(Mask.offset m ⟨a,p.toNat,0⟩%4).toNat,by omega⟩

def cDelay (m : Table) (a : Fin 16) :=
  pair a (residue m a false) (residue m a true)

theorem bDelay_short (a : Fin 16) : bDelay a≤46 := by revert a;decide +kernel

theorem cDelay_short (m : Table) (a : Fin 16) :
    (cDelay m a).1≤39 ∧ (cDelay m a).2≤39 :=
  (show ∀ (a : Fin 16) (i j : Fin 4), (pair a i j).1≤39 ∧ (pair a i j).2≤39
    by decide +kernel) _ _ _

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem small_b : ∀ (a : Fin 16) (b c : Fin 4),
    (sweep 1 (word (small a b c)) (bDelay a)).testBit 1=high b.val := by
  decide +kernel

private def takeC (w : Nat) (d : Nat × Nat) :=
  (sweep 1 w d.1).testBit 0 ^^ (sweep 1 w d.2).testBit 1

set_option maxRecDepth 5000 in
set_option maxHeartbeats 9000000 in
private theorem small_c : ∀ (a : Fin 16) (b c i j : Fin 4),
    let s := small a b c
    takeC (word s) (pair a i j)=high (s.c-(if s.p then j.val else i.val : Nat)) := by
  decide +kernel

private theorem word_b (s : State) :
    (sweep 1 (word s) (bDelay s.a)).testBit 1=high s.b := by
  obtain ⟨b,c,i,j,e⟩ := reduce s
  have h : s.b=(b.val:Int)+4*i := by rw [e];simp only [State.shift,small];omega
  rw [h,high_shift]
  have w := congrArg word e
  rw [word_shift] at w
  rw [w]
  exact small_b _ _ _

private theorem word_c (s : State) (i j : Fin 4) :
    takeC (word s) (pair s.a i j)=high (s.c-(if s.p then j.val else i.val : Nat)) := by
  obtain ⟨b,c,k,l,e⟩ := reduce s
  have h : s.c=(c.val:Int)+4*l := by rw [e];rfl
  have g : s.b=(b.val:Int)+4*k := by rw [e];simp only [State.shift,small];omega
  have p : s.p=(small s.a b c).p := by
    rw [State.p,g,show ((b.val:Int)+4*k)%2=b.val%2 by omega]
    simp [State.p,small]
  have w := congrArg word e
  rw [word_shift] at w
  rw [w,small_c,p,h]
  generalize (if (small s.a b c).p then j.val else i.val : Nat)=u
  rw [show (c.val:Int)+4*l-u=(c.val:Int)-u+4*l by omega,high_shift]
  rfl

private theorem residue_eq (m : Table) (s : State) :
    ((residue m s.a s.p).val:Int)=Mask.offset m s%4 := by
  let r : State := ⟨s.a,s.p.toNat,0⟩
  have b : (s.p.toNat:Int)+2*(s.b/2)=s.b := by
    by_cases h : s.b%2=1 <;> simp [State.p,h] <;> omega
  have t : r.shift (s.b/2) s.c=s := by simp [State.shift,r,b]
  have e := Mask.offset_shift m r (s.b/2) s.c
  rw [t] at e
  change (((Mask.offset m r%4).toNat:Int))=_
  omega

theorem observe_b (m : Table) (s : State) :
    (sweep 1 (code m s) (bDelay s.a)).testBit 1=high s.b :=
  word_b (lift m s)

theorem observe_c (m : Table) (s : State) :
    let d := cDelay m s.a
    ((sweep 1 (code m s) d.1).testBit 0 ^^
      (sweep 1 (code m s) d.2).testBit 1)=high s.c := by
  change takeC (word (lift m s)) (pair (lift m s).a _ _)=_
  rw [word_c]
  have r := residue_eq m s
  change high (s.c+Mask.offset m s-↑(if s.p then (residue m s.a true).val
    else (residue m s.a false).val))=high s.c
  have v : ↑(if s.p then (residue m s.a true).val else (residue m s.a false).val)=
      Mask.offset m s%4 := by
    cases p : s.p <;> simpa only [p,if_true,Bool.false_eq_true,if_false] using r
  rw [v,show s.c+Mask.offset m s-Mask.offset m s%4=s.c+4*(Mask.offset m s/4) by omega,
    high_shift]

variable {x : Row} {j : Int}

/-- The 28-ray controller still starts two cells above this strip. -/
theorem upper (m : Table) (s : State) (h : Strip x j (code m s)) :
    Strip x (j+2) (Mask.code m s) := by
  intro i
  rw [← top,Nat.testBit_shiftRight,show j+2+↑i=j+↑(2+i:Nat) by omega,h]

theorem digits (m : Table) (s : State) (h : Strip x j (code m s)) :
    frame x (bDelay s.a) (j+1)=high s.b ∧
    (frame x (cDelay m s.a).1 j ^^ frame x (cDelay m s.a).2 (j+1))=high s.c := by
  refine ⟨(h.after _ 1).trans (observe_b m s),?_⟩
  have a := h.after (cDelay m s.a).1 0
  have b := h.after (cDelay m s.a).2 1
  simp only [Int.natCast_zero,Int.add_zero] at a
  simp only [Int.natCast_one] at b
  rw [a,b]
  exact observe_c m s

end Rule30.Double.Wide
