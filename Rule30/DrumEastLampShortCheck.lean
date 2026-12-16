import Rule30.DrumEastLampShortTable

/-! Check all possible transitions in parallel. Lane i describes the
pair of truth tables packed in the low and high bytes of i. A layer
chooses a separate five-bit instruction in every lane. -/
namespace Rule30.DrumEast.Lamp.Branch.Short
open Plan.Packed (ones)
open Rotor.Front.Pair.Compass.Cases (band band_at)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

abbrev Index := Fin 65536

def full := ones 65536
def fill (x : Bool) := if x then full else 0
def mux (x y z : Nat) := z ^^^ (x &&& (y ^^^ z))

def bits (p q r s t : Bool) :=
  p.toNat+2*q.toNat+4*r.toNat+8*s.toNat+16*t.toNat

def select (l : Layer) (i : Index) :=
  bits (l.g0.testBit i.val) (l.g1.testBit i.val) (l.g2.testBit i.val)
    (l.g3.testBit i.val) (l.read.testBit i.val)

def out (l : Layer) (d : Bool) (a b : Nat) :=
  let x := l.g0 ^^^ fill d
  let restrict := a &&& (b ||| (full ^^^ x))
  let front := a ^^^ (b &&& x)
  let gate := mux a (mux b l.g3 l.g2) (mux b l.g1 l.g0)
  mux l.read (mux (l.g1 ||| l.g2 ||| l.g3) restrict front) gate

def invalid (l : Layer) :=
  let mark := l.g1 &&& l.g2 &&& (full ^^^ (l.g0 ||| l.g3 ||| l.read))
  mark ||| (l.read &&& (l.g2 ||| l.g3))

def threshold : Nat → Nat → Nat
  | _,0 => full
  | 0,_+1 => 0
  | k+1,n+1 => threshold k (n+1) ||| ((layer k).read &&& threshold k n)

def simulate (d a b : Bool) : Nat → Nat × Nat
  | 0 => (fill a,fill b)
  | k+1 =>
    let q := simulate d a b k
    (q.2,out (layer k) d q.1 q.2)

def bit (a b d : Bool) := 4*a.toNat+2*b.toNat+d.toNat

/-- After ten quiet commands the dedicated XOR marker finishes
the update. Every possible truth table pair has its own lane. -/
theorem certified : ∀d a b,
    let q := simulate d a b 10
    q.2=band 16 (bit a b d) ∧ (q.1 ^^^ q.2)=band 16 (8+bit a b d) := by
  decide +kernel

theorem valid : ∀k : Fin 10,invalid (layer k.val)=0 := by decide +kernel
theorem limited : threshold 10 4=0 := by decide +kernel

theorem fullBit (i : Index) : full.testBit i.val=true := by simp [full,i.isLt]

theorem fillBit (i : Index) (d : Bool) : (fill d).testBit i.val=d := by
  cases d
  · simp [fill]
  exact fullBit i

theorem muxBit (i : Index) (x y z : Nat) :
    (mux x y z).testBit i.val=if x.testBit i.val then y.testBit i.val else z.testBit i.val := by
  simp only [mux,Nat.testBit_xor,Nat.testBit_and]
  exact (show ∀a b c : Bool,xor c (a && xor b c)=(if a then b else c) by decide) _ _ _

private theorem scalar : ∀p q r s t d a b : Bool,
    let x := xor p d
    let g := if a then (if b then s else r) else (if b then q else p)
    (if t then (if q || r || s then a && (b || xor true x) else xor a (b && x)) else g)=
      write (bits p q r s t) d a b := by decide +kernel

theorem outBit (i : Index) (l : Layer) (d : Bool) (a b : Nat) :
    (out l d a b).testBit i.val=write (select l i) d (a.testBit i.val) (b.testBit i.val) := by
  simp only [out,muxBit,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,fullBit,fillBit,select]
  exact scalar ..

theorem legal (i : Index) {k : Nat} (h : k<10) :
    select (layer k) i<20 ∧ select (layer k) i≠6 := by
  have e := congrArg (fun z => Nat.testBit z i.val) (valid ⟨k,h⟩)
  simp only [invalid,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,fullBit,Nat.zero_testBit] at e
  exact (show ∀p q r s t : Bool,
    ((q && r && xor true (p || s || t)) || (t && (r || s)))=false →
      bits p q r s t<20 ∧ bits p q r s t≠6 by decide) _ _ _ _ _ e

def reads (i : Index) : Nat → Nat
  | 0 => 0
  | k+1 => reads i k + if select (layer k) i<16 then 0 else 1

theorem reached (i : Index) (k n : Nat) : (threshold k n).testBit i.val=true ↔ n≤reads i k := by
  induction k generalizing n with
  | zero =>
    cases n
    · simp [threshold,fullBit]
    simp [threshold,reads]
  | succ k ih =>
    cases n with
    | zero => simp [threshold,fullBit]
    | succ n =>
      have e : (layer k).read.testBit i.val=true ↔ 16≤select (layer k) i :=
        (show ∀p q r s t : Bool,t=true ↔ 16≤bits p q r s t by decide) _ _ _ _ _
      rw [threshold,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,ih,ih,e,reads]
      split <;> omega

theorem bound (i : Index) : reads i 10≤3 := by
  have h := reached i 10 4
  rw [limited,Nat.zero_testBit] at h
  by_cases e : 4≤reads i 10
  · exact False.elim (Bool.noConfusion (h.mpr e))
  omega

end Rule30.DrumEast.Lamp.Branch.Short
