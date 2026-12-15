import Rule30.CompassBellApertureTernaryCore

/-!
The same 33-site window implements every ternary Boolean function.
One of the three literal operands returns with the result every
120 ticks. Each turn contains four genuine additions, including
the two high-digit comparisons with the original low operand.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Ternary

open Watched (alarm)
open Watched.Control.Twelve
open Watched.Control.Twelve.Stagger.Return
open Reuse (Decision)

abbrev Function3 := Bool → Bool → Bool → Bool

private def word (a b c d e f g h : Bool) : Op :=
  ⟨a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat+64*g.toNat+128*h.toNat,by
    have p := a.toNat_le
    have q := b.toNat_le
    have r := c.toNat_le
    have s := d.toNat_le
    have t := e.toNat_le
    have u := f.toNat_le
    have v := g.toNat_le
    have w := h.toNat_le
    omega⟩

def index (f : Function3) := word
  (f false false false) (f true false false) (f false true false) (f true true false)
  (f false false true) (f true false true) (f false true true) (f true true true)

set_option maxHeartbeats 3000000 in
private theorem bits : ∀ a b c d e f g h : Bool,
    let i := word a b c d e f g h
    value i false false false=a ∧ value i true false false=b ∧
    value i false true false=c ∧ value i true true false=d ∧
    value i false false true=e ∧ value i true false true=f ∧
    value i false true true=g ∧ value i true true true=h := by decide +kernel

theorem lookup (f : Function3) (x y z : Bool) : value (index f) x y z=f x y z := by
  obtain ⟨a,b,c,d,e,i,g,h⟩ := bits
    (f false false false) (f true false false) (f false true false) (f true true false)
    (f false false true) (f true false true) (f false true true) (f true true true)
  cases z <;> cases y <;> cases x
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact i
  · exact g
  · exact h

def data (f : Function3) (b : List Bool) :=
  payload (index f) (b[0]?.getD false) (b[1]?.getD false) (b[2]?.getD false)

def compiled (n : Nat) (f : Function3) := code 9 n (data f)
def row (n : Nat) (f : Function3) (x y z : Bool) := (compiled n f).row [x,y,z]
def origin (n : Nat) := site (4*n+9) 0

theorem realizes (n : Nat) (f : Function3) (x y z : Bool) :
    row n f x y z=line 9 n (payload (index f) x y z) :=
  installed 9 n (data f) [x,y,z] (by omega)

theorem inputs (n : Nat) (f : Function3) (x y z : Bool) :
    let s := row n f x y z
    let d := 4*n+9
    s (site d 1)=x ∧ s (site d 17)=y ∧ s (site d 18)=z ∧
    Watched.flip s (site d 1)=row n f (!x) y z ∧
    Watched.flip s (site d 17)=row n f x (!y) z ∧
    Watched.flip s (site d 18)=row n f x y (!z) := by
  simp only [realizes]
  exact literals _ _ _ _ _

private theorem width (g : Op) (x y z : Bool) : payload g x y z<2^33 := by
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (bound _) ?_) ?_) ?_
  · cases x <;> decide
  · cases y <;> decide
  · cases z <;> decide

private theorem lower {j d : Nat} (a : j<12*d) (x : Nat) :
    (pack d x).testBit j=(1992:Nat).testBit (j%12) := by
  have r : Watched.Match (pack d x >>> (12*(j/12))) 1992 12 :=
    Watched.Match.same (count d x (by omega))
  have q := r (j%12) (by omega)
  rw [Nat.testBit_shiftRight,show 12*(j/12)+j%12=j by omega] at q
  exact q

/-- Outside 33 consecutive sites all the functions and all the
literal triples have the identical initial row at a given n. -/
theorem common (n : Nat) (f g : Function3) (x y z a b c : Bool) (i : Int)
    (h : i<origin n ∨ origin n+33≤i) :
    row n f x y z i=row n g a b c i := by
  rw [realizes,realizes,line,line,Stagger.start,Stagger.start,launchBits,launchBits]
  unfold origin site at h
  by_cases e : i≤0
  · obtain ⟨j,rfl⟩ : ∃j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [Watched.Control.left,Watched.Control.left]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [Watched.Control.right,Watched.Control.right]
  by_cases l : j<12*(4*n+9)
  · rw [lower l,lower l]
  obtain ⟨k,rfl⟩ : ∃k,j=12*(4*n+9)+k := ⟨j-12*(4*n+9),by omega⟩
  have zero (q : Op) (r s t : Bool) : (payload q r s t).testBit k=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width q r s t)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [←Nat.testBit_shiftRight,←Nat.testBit_shiftRight,extract,extract,zero,zero]

theorem loaded (f : Function3) (x y z : Bool) :
    Enters 9 (payload (index f) x y z) x (f x y z) := by
  have e := enters (index f) x y z
  rw [lookup] at e
  exact e

theorem normal (n : Nat) (f : Function3) (x y z : Bool) :
    Decision (row n f x y z) (358+120*n) (f x y z) := by
  rw [realizes,show 358+120*n=duration 9 n by unfold duration Stagger.Return.clock;omega]
  exact (loaded f x y z).result _

theorem alarm_iff (n : Nat) (f : Function3) (x y z : Bool) :
    alarm.eventually ((compiled n f).row [x,y,z]) ↔ f x y z=true := by
  change alarm.eventually (row n f x y z) ↔ _
  rw [realizes]
  exact (loaded f x y z).eventual _

theorem repeated (j k : Nat) (f : Function3) (x y z : Bool) :
    let s := row (j+(k+1)) f x y z
    let t := run s (270+120*j)
    let v := f x y z
    Position t (4*k+4) x v ∧
    Position (run t 30) (4*k+3) (!x) (v ^^ x) ∧
    Position (run t 60) (4*k+2) x (!v) ∧
    Position (run t 90) (4*k+1) (!x) (!(v ^^ x)) ∧
    Position (run t 120) (4*k) x v := by
  dsimp only
  rw [realizes]
  exact (loaded f x y z).stages j k

theorem reversed (j k : Nat) (f : Function3) (x y z : Bool) :
    let s := row (j+(k+1)) f x y z
    let t := run s (270+120*j)
    let v := f x y z
    let w := altered t (4*(k+1)) x v
    t (site (4*(k+1)) 17)=(!x) ∧ t (site (4*(k+1)) 21)=x ∧
    w (site (4*(k+1)) 22)=x ∧ w (site (4*(k+1)) 35)=v ∧
    Position (run w 120) (4*k) x (!v) ∧
    Decision w (120*(k+1)+88) (!v) ∧
    (alarm.eventually w ↔ ¬alarm.eventually s) := by
  dsimp only
  rw [realizes]
  have h := loaded f x y z
  obtain ⟨a,b,c,d,_,e,_,q⟩ := h.live j k
  exact ⟨a,b,c,d,e,q,h.opposite j k⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Ternary
