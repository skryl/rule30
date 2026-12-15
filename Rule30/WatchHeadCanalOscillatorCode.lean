import Rule30.WatchHeadCanalOscillatorClock

/-! Pick a capacity B. Every promised word of length at most B
uses one receiver, the same finite data interval and the same
stationary oscillator. The sender is the existing Cable encoding. -/
namespace Rule30.SparseTag.Tide.Beat
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open Cable.Oscillator
set_option maxRecDepth 4500

def tempo (B : Nat) := 64*Duel.budget B
def boundary (B : Nat) := home (tempo B)+Fixed.rightEdge B
def width (B : Nat) := (boundary B-site 0).toNat
def input (B : Nat) (w : Bits) := attach (tempo B) (Fixed.transmitter.row w)
def encode (L : Nat) (f : Bits → Row) : Encoding where
  left := Rounds.left
  right := ⟨[false],by decide⟩
  start _ := site 0
  data w := List.ofFn fun i : Fin L => f w (site 0+↑i.val)

def code (B : Nat) := encode (width B) (input B)

private theorem extent (L : Nat) (f : Bits → Row) (w : Bits) :
    (encode L f).start w=9 ∧ ((encode L f).data w).length=L := ⟨rfl,List.length_ofFn⟩

theorem footprint (B : Nat) (w : Bits) :
    (code B).start w=9 ∧ ((code B).data w).length=width B := extent _ _ w

theorem allowance {m n : Nat} (a : m≤n) : deadline m≤deadline n := by
  have p : m.log2≤n.log2 := by
    by_cases h : m=0
    · simp [h]
    exact (Nat.le_log2 (by omega : n≠0)).mpr (Nat.le_trans (Nat.log2_self_le h) a)
  have z := Nat.mul_le_mul (Nat.add_le_add_right p 1) (Nat.mul_le_mul_left 7 a)
  unfold deadline extra
  omega

theorem monotone {m n : Nat} (a : m≤n) : Duel.budget m≤Duel.budget n := by
  have z := allowance a
  unfold Duel.budget Couple.maximum
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  rw [show target.width=7 from rfl]
  omega

theorem farther {m n : Nat} (a : m≤n) : Fixed.rightEdge m≤Fixed.rightEdge n := by
  have z := allowance a
  rcases Nat.eq_or_lt_of_le z with e|e
  · unfold Fixed.rightEdge;rw [e];omega
  have l := (seed program).decreasing (show 3*deadline m+2<3*deadline n+2 by omega)
  unfold Fixed.rightEdge
  omega

theorem aligned (B : Nat) : 4∣tempo B := by unfold tempo;omega

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool)

def start := attach (tempo B) (sender xs n b).packet

theorem selected : input B (raw xs n b)=start B xs n b := by
  rw [input,Fixed.packet];rfl

variable (a : size xs.length n≤B)
include a

theorem clearance : 64*time xs n≤tempo B :=
  Nat.mul_le_mul_left 64 (Nat.le_trans (bound xs n) (monotone a))

theorem fits : 30*time xs n≤tempo B := by have := clearance B xs n a;omega

def build (a : size xs.length n≤B) : Device :=
  ⟨sender xs n b,tempo B,fits B xs n a,aligned B⟩

def clock (a : size xs.length n≤B) := (build B xs n b a).clock

omit a in
private theorem linked (q : Device) : q.clock.x=q.physical := rfl

theorem actual : (clock B xs n b a).x=start B xs n b := linked (build B xs n b a)

theorem loaded : (clock B xs n b a).Loaded program :=
  (build B xs n b a).loaded (Focus.agedLoaded (seed program) (Tide.shift xs.length n)
    (Focus.literal program))

theorem synced : calibrated (start B xs n b) (tempo B) :=
  (build B xs n b a).synced

theorem blank (i : Int) (h : boundary B≤i) : start B xs n b i=false := by
  have z := farther a
  have l := (seed program).decreasing (show 0<3*deadline B+2 by omega)
  have p : (seed program).tap 0≤radius := by
    have r : (seed program).d≤radius := (enough xs n).1
    unfold Rotor.Front.Pair.Compass.Queue.Fast.Clock.tap
    omega
  unfold boundary at h
  rw [start,attach,if_neg (by unfold Fixed.rightEdge home at h;unfold Cable.Oscillator.seam;omega),
    Cable.translate]
  exact Fixed.remoteEast xs n b _ (by omega)

omit a in
private theorem assemble (B : Int) (f : Bits → Row) (w : Bits) (x : Row) (e : f w=x)
    (l : Base x (site 0) 47) (r : ∀i≥B,x i=false) :
    (encode (B-site 0).toNat f).row w=x := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  rw [e]
  split
  · rename_i h
    rw [l _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [r _ (by omega)]
  simp [Period.read]

theorem encoded : (code B).row (raw xs n b)=start B xs n b :=
  assemble (boundary B) (input B) _ _ (selected B xs n b) (synced B xs n b a).armed.1 (blank B xs n b a)

end Rule30.SparseTag.Tide.Beat
