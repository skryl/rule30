import Rule30.CompassGrowthCounterScaleDepth

/-!
Recover the launch index and instruction using a single moving
snapshot with sufficient precision. Only the single-pulse phase
taps are read. No input registers, left endpoint or timing history
are arguments of the decoder.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
open HeadContact (single)
open Odometer (Clock)
open Ruler (frame)

def high (m : Nat) := low m+2*period m
def precision (m : Nat) := (high m).log2+1
def find (t : Nat) := Odometer.first (fun m => decide (t<high m)) t
def identify (t : Nat) : Place :=
  let m := find t
  let offset := t-low m
  if offset<period m then .back m (finish m-offset)
  else .out m (length m-(finish m-(offset-period m)))

def phase (z : Row) (w : Nat) := single.count (Tally.crop (radius w) z) w
def decode (z : Row) (w : Nat) := identify (phase z w)

theorem identified {p : Place} (h : Valid p) : identify (time p)=p := by
  have l := limits (mass h)
  obtain ⟨a,b⟩ := interval h
  have c : p.mass≤time p := by
    have e : (6*p.mass-1)*1≤low p.mass := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_one] at e
    omega
  have d : find (time p)=p.mass := by
    apply Tally.found c (decide_eq_true b)
    intro j hj
    have f := separated hj
    exact decide_eq_false (by unfold high;omega)
  have g := window h
  rw [identify,d,time,base,split_time (mass h)]
  cases p with
  | out m k =>
    have u := h.2
    simp only [Place.side,Place.mass,Place.left,Bool.false_eq_true,if_false] at *
    unfold age at *
    simp only [Place.mass,Place.left] at *
    rw [if_neg (by omega)]
    congr 1
    omega
  | back m v =>
    simp only [Place.side,Place.mass,Place.left,if_true] at *
    unfold age at *
    simp only [Place.mass,Place.left] at *
    rw [if_pos (by omega)]
    congr 1
    omega

theorem measured {p : Place} (h : Valid p) {w : Nat} (u : precision p.mass≤w) :
    phase (row p) w=time p := by
  have e : time p<high p.mass := (interval h).2
  have l : time p<2^w :=
    Nat.lt_of_lt_of_le (Nat.lt_trans e Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) u)
  apply single.clock.exact_phase (delay:=id) (fun _ _ _ _ => rfl) _ _ _ l
  intro i hi
  have b : single.distance i≤radius w := by
    by_cases eq : i=w-1
    · rw [eq];exact Nat.le_refl _
    exact Nat.le_of_lt (single.increasing (by omega))
  have k : single.clock.tap i+1≤radius w := b
  have a : single.phase (time p)=row p := by
    change frame single.seed (1*time p)=frame single.seed (time p)
    rw [Nat.one_mul]
  change Tally.crop (radius w) (row p) (0-1-↑(single.clock.tap i))=_
  rw [Tally.crop,if_pos (by omega),Clock.sample,single.state,←a]
  rfl

theorem decoded {p : Place} (h : Valid p) {w : Nat} (u : precision p.mass≤w) :
    decode (row p) w=p ∧ report (decode (row p) w)=read (row p) p.mass := by
  rw [decode,measured h u,identified h,readout h]
  exact ⟨rfl,rfl⟩

theorem snapshot (x y k w : Nat)
    (h : precision (visit (beginAt x y) k).mass≤w) :
    let p := beginAt x y
    let z := frame (code.row (Growth.input x y)) (elapsed p k)
    decode z w=visit p k ∧ report (decode z w)=config false x y k := by
  have a := (installed x y).1
  have b := (traces a k).1
  have c := (scheduled a k).2.2.2
  have d := (loop x y k).2.1
  dsimp only at d ⊢
  rw [prepare,seed,c] at d ⊢
  exact ⟨(decoded b h).1,(decoded b h).2.trans d⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
