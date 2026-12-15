import Rule30.TwoSixChainStart

/-!
One serial selector serves both registers. The output header
announces which way to group each digit's bit and trit. This
ensures every data port is a projection of just one old digit,
including when the source test fails.
-/
namespace Rule30.Two.Six.Chain

def reversed : Mode → Bool
  | .triple | .half => true
  | _ => false

def pack (r : Bool) (d : Nat) := if r then 2*(d%3)+d/3 else d
def unpack (r : Bool) (d : Nat) := if r then 3*(d%2)+d/2 else d

theorem inverse (r : Bool) {d : Nat} (v : d<6) : unpack r (pack r d)=d := by
  exact (show ∀ r : Bool, ∀ d : Fin 6, unpack r (pack r d.val)=d.val by decide) r ⟨d,v⟩

theorem small (r : Bool) {d : Nat} (v : d<6) : pack r d<6 := by
  exact (show ∀ r : Bool, ∀ d : Fin 6, pack r d.val<6 by decide) r ⟨d,v⟩

/-- On both paths the low output bit and the upper two bits come
from separate single-digit functions. -/
def low : Mode → Nat → Nat → Nat → Nat
  | .twice, a, _, _ => a/3
  | .triple, _, b, _ => b%2
  | .half, _, _, c => c%2
  | .third, _, b, _ => b/3
  | .stay, _, b, _ => b%2

def high : Mode → Nat → Nat → Nat → Nat
  | .twice, _, b, _ => b%3
  | .triple, a, _, _ => a/2
  | .half, _, b, _ => b/2
  | .third, _, _, c => c%3
  | .stay, _, b, _ => b/2

def port (m : Mode) (a b c : Nat) (i : Fin 3) : Pair :=
  (if i.val=0 then (low m a b c).testBit 0 else (high m a b c).testBit (i.val-1),
   (pack (reversed m) b).testBit i.val)

theorem fields (m : Mode) (a b c : Nat) (u : a<6) (v : b<6) (_w : c<6) :
    low m a b c<2 ∧ high m a b c<3 ∧
    2*high m a b c+low m a b c=pack (reversed m) (gate m a b c) := by
  cases m <;> simp only [low,high,pack,reversed,gate] <;> simp <;> omega

theorem chosen (m : Mode) (a b c : Nat) (i : Fin 3) (s : Bool)
    (u : a<6) (v : b<6) (w : c<6) :
    pick (port m a b c i) s=(pack (reversed m) (gate (Cell.active m s) a b c)).testBit i.val := by
  cases s with
  | false => rfl
  | true =>
    obtain ⟨l,r,e⟩ := fields m a b c u v w
    have f : ∀ a : Fin 2, ∀ b : Fin 3, ∀ i : Fin 3,
        (if i.val=0 then a.val.testBit 0 else b.val.testBit (i.val-1))=
          (2*b.val+a.val).testBit i.val := by decide +kernel
    rw [show Cell.active m true=m by rfl,← e]
    exact f ⟨_,l⟩ ⟨_,r⟩ i

end Rule30.Two.Six.Chain
