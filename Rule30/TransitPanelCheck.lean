import Rule30.TransitPanelWall

/-!
Trace all 32 alignments at once. Bit 32t+r represents the r-th
receiver at delay t. The first two intervals must both supply all
1,024 projected actions. The last interval must supply all 32
responses of the next cell to its neighbor. All checks reduce
inside the kernel. The remaining modules prove their meaning.
-/
namespace Rule30.Transit.Panel.Packed
open Plan.Packed (ones)

def ticks := 22016
def cut := 9504
def finish := 21600

def trim (B : Nat) : Nat → Nat
  | 0 => ones B
  | n+1 =>
    let q := trim B n
    q ||| (q <<< (16*B*2^n))

def spread (w B : Nat) : Nat → Nat
  | 0 => w &&& ones B
  | n+1 =>
    let v := spread w (2*B) n
    (v ||| (v <<< (15*B))) &&& trim B (n+1)

def spray (w : Nat) := spread w 32

def feed (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => feed j n ||| (spray (wall n >>> (2*n+j)) 11 <<< (32*n))

def mask := ones (32*ticks)

def scan (w : Nat) : Nat → Nat
  | 0 => w &&& mask
  | k+1 =>
    let v := scan w k
    (v ^^^ (v <<< (32*2^k))) &&& mask

def total (w : Nat) := (scan w 15 <<< 32) &&& mask

def invert (w : Nat) (a : Bool) := if a then w ^^^ mask else w

def A (a : Bool) := invert (total (feed 1 16 ||| feed 2 16)) a
def B (a b : Bool) := invert (total (A a ||| feed 1 16)) b
def C (a b c : Bool) := invert (total (A a ||| B a b)) c
def D (a b c : Bool) := total (B a b ||| C a b c)

def accept (w : Nat) (a : Bool) := invert w (!a)

def select (a b c d e f g h i j : Bool) :=
  accept (A false) a &&& accept (B false false) b &&& accept (B true false) c &&&
  accept (D false false false) d &&& accept (D true false false) e &&&
  accept (D false true false) f &&& accept (D true true false) g &&&
  accept (D false false true) (d ^^ h) &&& accept (D true false true) (e ^^ i) &&&
  accept (D false true true) (f ^^ (h ^^ j)) &&& accept (D true true true) (g ^^ (i ^^ j))

def fold (w : Nat) : Nat → Nat
  | 0 => w &&& ones 32
  | n+1 => fold (w ||| (w >>> (32*2^n))) n
def seen (a b c d e f g h i j : Bool) :=
  let w := select a b c d e f g h i j
  fold (w &&& ones (32*cut)) 14 = ones 32 ∧ fold ((w >>> (32*cut)) &&& ones (32*(finish-cut))) 14 = ones 32
instance (a b c d e f g h i j : Bool) : Decidable (seen a b c d e f g h i j) := by
  unfold seen; infer_instance

/-- Change in E from a change in the initial D. -/
def response (a b c : Bool) := total (invert (C a b c) true)

def senses (a b c d k : Bool) :=
  accept (response false false false) a &&& accept (response true false false) b &&&
  accept (response false true false) c &&& accept (response true true false) d &&&
  accept (response false false true) (a ^^ k) &&& accept (response true false true) (b ^^ k) &&&
  accept (response false true true) (c ^^ k) &&& accept (response true true true) (d ^^ k)

def detects (a b c d k : Bool) :=
  fold ((senses a b c d k >>> (32*finish)) &&& ones (32*(ticks-finish))) 9 = ones 32

instance (a b c d k : Bool) : Decidable (detects a b c d k) := by unfold detects; infer_instance

-- Split the kernel reductions to keep the maximum memory bounded.
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem case0000 : ∀ e f g h i j : Bool,
    seen false false false false e f g h i j := by decide +kernel

private theorem case0001 : ∀ e f g h i j : Bool,
    seen false false false true e f g h i j := by decide +kernel

private theorem case0010 : ∀ e f g h i j : Bool,
    seen false false true false e f g h i j := by decide +kernel

private theorem case0011 : ∀ e f g h i j : Bool,
    seen false false true true e f g h i j := by decide +kernel

private theorem case0100 : ∀ e f g h i j : Bool,
    seen false true false false e f g h i j := by decide +kernel

private theorem case0101 : ∀ e f g h i j : Bool,
    seen false true false true e f g h i j := by decide +kernel

private theorem case0110 : ∀ e f g h i j : Bool,
    seen false true true false e f g h i j := by decide +kernel

private theorem case0111 : ∀ e f g h i j : Bool,
    seen false true true true e f g h i j := by decide +kernel

private theorem case1000 : ∀ e f g h i j : Bool,
    seen true false false false e f g h i j := by decide +kernel

private theorem case1001 : ∀ e f g h i j : Bool,
    seen true false false true e f g h i j := by decide +kernel

private theorem case1010 : ∀ e f g h i j : Bool,
    seen true false true false e f g h i j := by decide +kernel

private theorem case1011 : ∀ e f g h i j : Bool,
    seen true false true true e f g h i j := by decide +kernel

private theorem case1100 : ∀ e f g h i j : Bool,
    seen true true false false e f g h i j := by decide +kernel

private theorem case1101 : ∀ e f g h i j : Bool,
    seen true true false true e f g h i j := by decide +kernel

private theorem case1110 : ∀ e f g h i j : Bool,
    seen true true true false e f g h i j := by decide +kernel

private theorem case1111 : ∀ e f g h i j : Bool,
    seen true true true true e f g h i j := by decide +kernel

theorem checked : ∀ a b c d e f g h i j : Bool, seen a b c d e f g h i j := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d
  · exact case0000
  · exact case0001
  · exact case0010
  · exact case0011
  · exact case0100
  · exact case0101
  · exact case0110
  · exact case0111
  · exact case1000
  · exact case1001
  · exact case1010
  · exact case1011
  · exact case1100
  · exact case1101
  · exact case1110
  · exact case1111

theorem detected : ∀ a b c d k : Bool, detects a b c d k := by decide +kernel

end Rule30.Transit.Panel.Packed
