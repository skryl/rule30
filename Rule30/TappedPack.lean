import Rule30.CoupledCPU
import Rule30.TappedSix

/-!
Parallel kernel verification of moving windows. Every lane has a
40-cell data strip followed by the same periodic background.
-/
namespace Rule30.Ruler.Tapped.Six.Batch
open Plan.Packed
open CoupledCPU (blocks)

def ribbon (L : Nat) (f : Nat → Nat) :=
  join L 40 (blocks L (fun i => pack (fun j => (f j).testBit i) L) 40) 0

def evolve (L r : Nat) : Nat → Nat
  | 0 => r
  | n+1 => evolve L (update L r) n

def fence (L : Nat) := ribbon L (fun _ => CountRail.guard)
def beat (L r : Nat) := evolve L (join L 40 r (fence L)) 12 &&& ones (L*40)
def scan (L r : Nat) : Nat → Nat
  | 0 => r
  | n+1 => scan L (beat L r) n

def evaluate (L r : Nat) : Nat → Nat
  | 0 => r
  | n+1 => match beat L r with
    | 0 => evaluate L 0 n
    | z+1 => evaluate L (z+1) n

theorem evaluate_eq (L r n : Nat) : evaluate L r n = scan L r n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [evaluate,scan]
    split <;> rename_i h <;> rw [h,ih]

variable {L i j r a : Nat}

private theorem inner (hj : j<L) (f : Nat → Nat) (n : Nat) (hi : i<n) :
    bit L (blocks L f n) i j = (f i).testBit j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [blocks]
    by_cases lt : i<n
    · rw [join_left hj lt,ih lt]
    rw [show i=n by omega,join_right (Nat.le_refl _)]
    simp [bit]

theorem ribbon_bit (hj : j<L) (f : Nat → Nat) (hi : i<40) :
    bit L (ribbon L f) i j = (f j).testBit i := by
  rw [ribbon,join_left hj hi,inner hj _ _ hi,pack_bit]
  simp [hj]

def Fits (L r j a n : Nat) := ∀ i < n, bit L r i j = a.testBit i

theorem append (hj : j<L) (h : Fits L r j a 40) :
    Fits L (join L 40 r (fence L)) j (join 1 40 a CountRail.guard) 80 := by
  intro i hi
  have goal : (join 1 40 a CountRail.guard).testBit i =
      bit 1 (join 1 40 a CountRail.guard) i 0 := by simp [bit]
  rw [goal]
  by_cases lo : i<40
  · rw [join_left hj lo,join_left (by decide) lo,h i lo]
    simp [bit]
  rw [join_right (by omega),join_right (by omega),fence,ribbon_bit hj _ (by omega)]
  simp [bit]

theorem evolves {n t : Nat} (h : Fits L r j a (n+2*t)) :
    Fits L (evolve L r t) j (Packet.evolve a t) n := by
  induction t generalizing r a with
  | zero => simpa [evolve,Packet.evolve] using h
  | succ t ih =>
    rw [evolve,Packet.evolve]
    apply ih
    intro k hk
    rw [update_bit,h _ (by omega),h _ (by omega),h _ (by omega)]
    simp only [update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,localRule]
    rw [Nat.add_comm 1,Nat.add_comm (2*1)]

theorem one (hj : j<L) (h : Fits L r j a 40) :
    Fits L (beat L r) j (Six.beat a) 40 := by
  intro i hi
  have p := append hj h
  have q := evolves (n:=40) (t:=12) (L:=L) (r:=join L 40 r (fence L)) (j:=j)
    (a:=join 1 40 a CountRail.guard) (fun k hk => p k (by omega)) i hi
  have lt : L*i+j<L*40 := by
    have le := Nat.mul_le_mul_left L hi
    rw [Nat.mul_succ] at le
    omega
  unfold bit at *
  rw [beat,Six.beat,Nat.testBit_and,Nat.testBit_and,q]
  simp [lt,hi]

theorem many (hj : j<L) (h : Fits L r j a 40) (n : Nat) :
    Fits L (scan L r n) j (Six.scan a n) 40 := by
  induction n generalizing r a with
  | zero => exact h
  | succ n ih =>
    rw [scan,Six.scan]
    exact ih (one hj h)

theorem sound {x : Row} {f g : Nat → Nat} {n : Nat} (hj : j<L)
    (init : Strip x (f j))
    (proof : scan L (ribbon L f) n = ribbon L g) :
    Strip (frame x (12*n)) (g j) := by
  have h := init.after n
  have packed := many (r:=ribbon L f) (a:=f j) hj
    (fun _ hi => ribbon_bit hj f hi) n
  rw [proof] at packed
  refine ⟨?_,h.tail⟩
  intro i hi
  rw [← ribbon_bit hj g hi,packed i hi,h.body i hi]

end Rule30.Ruler.Tapped.Six.Batch
