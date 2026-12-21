import Rule30.BobbinRelayRailTwinQuartetLines
import Rule30.BobbinRelayRailTwinQuartetPinChoice

/-!
Any even permutation, conditional on a particular assignment to two
positive operands. Each of the twelve rows contains one permutation's
four words, packed in low-bit-first order 00, 10, 01, 11. Each word
uses twelve slots, each with a two-bit contact number.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Corner
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 9000

abbrev Index := Fin 12

def image (p : Index) (j : Label) :=
  Positive.Choice.unpack ((0x1b87634e36d22dc9b19c78e4 >>> (8*p.val+2*Table.index j))%4)

def row : Index → Nat
  | 0 => 0x055445055445055445055445
  | 1 => 0x0c2d210d20e10930b12576c5
  | 2 => 0x2d012c0936c50d27852439d1
  | 3 => 0x2ce0cc0736ce06278b2ddecf
  | 4 => 0x8531b40539c60531b6267ac5
  | 5 => 0xaf238c0ef4c60f12db0d0b06
  | 6 => 0x850d8704b08704e0c62552eb
  | 7 => 0xaf27870e23ee0ee8ce257ec7
  | 8 => 0xb3b4070b39cd0f2b8e27b27b
  | 9 => 0x232b0809139d0d12d90512db
  | 10 => 0x255c6d0a36c60f278727de4d
  | _ => 0xb901b80b3ace0e2f8b2791b6

def contact (p : Index) (x y : Bool) (i : Nat) : Line.Contact :=
  match (row p >>> (24*(x.toNat+2*y.toNat)+2*i))%4 with
  | 0 => .fixed false
  | 1 => .fixed true
  | 2 => .left
  | _ => .right

private instance allLabels (p : Label → Prop) [DecidablePred p] : Decidable (∀j,p j) :=
  decidable_of_iff (p .a ∧ p .b ∧ p .c ∧ p .d) (by
    constructor
    · rintro ⟨a,b,c,d⟩ j
      cases j <;> assumption
    · exact fun h => ⟨h .a,h .b,h .c,h .d⟩)

theorem checked : ∀p x y a b j,
    Positive.eval (fun i=>(contact p x y i).read a b) j 12=
      if a=x ∧ b=y then image p j else j := by
  decide +kernel

structure Size (p : Line.Word) (w t : Nat) : Prop where
  width : Line.width p=w
  time : Line.time p=t
  phase : Line.Aligned p

def Does (p : Line.Word) (a b : Bool) (j k : Label) (s : Nat) :=
  Line.turn a b p j=k ∧ Line.plus a b p j=s

variable {p q : Line.Word} {w t u v r s : Nat} {a b : Bool} {i j k : Label}

theorem Size.append (h : Size p w t) (l : Size q u v) : Size (p++q) (w+u) (t+v) := by
  obtain ⟨f,g,_⟩ := Line.append p q false false .a
  refine ⟨by rw [f,h.width,l.width],by rw [g,h.time,l.time],?_⟩
  intro y m
  rcases List.mem_append.mp m with d|d
  · exact h.phase y d
  exact l.phase y d

theorem Does.append (h : Does p a b i j r) (l : Does q a b j k s) :
    Does (p++q) a b i k (r+s) := by
  obtain ⟨_,_,f,g⟩ := Line.append p q a b i
  exact ⟨by rw [f,h.1,l.1],by rw [g,h.1,h.2,l.2]⟩

def slots (f : Nat → Line.Contact) : Nat → Line.Word
  | 0 => []
  | z+1 => slots f z ++ [.pin (f z)]

theorem sizeSlots (f : Nat → Line.Contact) (n : Nat) :
    Size (slots f n) (2626*n) (1965*n) := by
  induction n with
  | zero => exact ⟨rfl,rfl,by simp [Line.Aligned,slots]⟩
  | succ n ih =>
    rw [slots,Nat.mul_succ,Nat.mul_succ]
    exact ih.append ⟨rfl,rfl,by simp [Line.Aligned,Line.Block.time]⟩

theorem doesSlots (f : Nat → Line.Contact) (n : Nat) (a b : Bool) (j : Label) :
    Does (slots f n) a b j (Positive.eval (fun i=>(f i).read a b) j n) 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ih.append (s:=0) (q:=[.pin (f n)]) ⟨rfl,rfl⟩

def atPair (p : Index) (x y : Bool) := slots (contact p x y) 12

theorem size (p : Index) (x y : Bool) : Size (atPair p x y) 31512 23580 :=
  sizeSlots _ _

theorem effect (p : Index) (x y a b : Bool) (j : Label) :
    Does (atPair p x y) a b j (if a=x ∧ b=y then image p j else j) 0 := by
  rw [←checked]
  exact doesSlots _ _ _ _ _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Corner
