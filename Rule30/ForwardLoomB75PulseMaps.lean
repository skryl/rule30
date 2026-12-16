import Rule30.ForwardLoomB75PulseWall

namespace Rule30.ForwardLoom.B75.Pulse
set_option Elab.async false

def bits (a b c d e : Bool) := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat
def packet (x : Row) := bits (x 1) (x 2) (x 3) (x 4) (x 5)
def changed (s : Nat) (l r : Bool) :=
  (((2*s+l.toNat) ^^^ (s ||| (s/2+16*r.toNat))) % 32)

theorem bound (x : Row) : packet x<32 :=
  (by decide +kernel : ∀a b c d e : Bool,bits a b c d e<32)
    (x 1) (x 2) (x 3) (x 4) (x 5)

theorem low (x : Row) : (packet x).testBit 0=x 1 :=
  (by decide +kernel : ∀a b c d e : Bool,(bits a b c d e).testBit 0=a)
    (x 1) (x 2) (x 3) (x 4) (x 5)

theorem nextBit (x : Row) : (packet x).testBit 1=x 2 :=
  (by decide +kernel : ∀a b c d e : Bool,(bits a b c d e).testBit 1=b)
    (x 1) (x 2) (x 3) (x 4) (x 5)

theorem literal (x : Row) : packet x=19 ↔
    x 1=true ∧ x 2=true ∧ x 3=false ∧ x 4=false ∧ x 5=true :=
  (by decide +kernel : ∀a b c d e : Bool,bits a b c d e=19 ↔
    a=true ∧ b=true ∧ c=false ∧ d=false ∧ e=true)
    (x 1) (x 2) (x 3) (x 4) (x 5)

theorem change (x : Row) : packet (step x)=changed (packet x) (x 0) (x 6) :=
  (by decide +kernel : ∀l a b c d e r : Bool,
    bits (localRule l a b) (localRule a b c) (localRule b c d)
      (localRule c d e) (localRule d e r)=changed (bits a b c d e) l r)
    (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

def mask (p : Bool) (k : Nat) :=
  let runs : List Nat := if p then
      [0x80000,0x10000000,0x80,0x1000100,0x20002000,0x100010,0x80808000,0x10001,0x1010001]
    else
      [0x89810889,0x3132113,0xa696e016,0xc4d5c455,0xc6c78447,0x46474447,0x46464446,
       0x44444444,0x88880888]
  runs[k]!

def valid (p : Bool) (k s : Nat) := (mask p k).testBit s=true
def event (s : Nat) := decide (s=19)
def admitted (s : Nat) := valid (event s) 0 s

set_option maxHeartbeats 5000000 in
theorem closed : ∀p : Bool,∀k : Fin 8,∀s : Fin 32,∀r : Bool,
    (mask p k.val).testBit s.val=true →
    (mask p (k.val+1)).testBit (changed s.val (clock k.val) r)=true := by
  decide +kernel

theorem ends : ∀p : Bool,∀s : Fin 32,(mask p 8).testBit s.val=true →
    (mask (event s.val) 0).testBit s.val=true := by decide +kernel

theorem sample : ∀p : Bool,∀s : Fin 32,(mask p 7).testBit s.val=true →
    s.val.testBit 0=false ∧ s.val.testBit 1=(!p) := by decide +kernel

theorem unique : ∀p : Bool,∀k : Fin 8,∀s : Fin 32,
    (mask p k.val).testBit s.val=true → (s.val=19 ↔ k.val=0 ∧ p=true) := by
  decide +kernel

end Rule30.ForwardLoom.B75.Pulse
