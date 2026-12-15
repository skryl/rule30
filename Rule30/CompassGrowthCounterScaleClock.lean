import Rule30.CompassGrowthCounterScale

/-!
At mass m put the copying leg at launch 6m−1 and the expanding
leg at 6m. At the final X test the newest auxiliary write is
available strictly before the next copying leg begins.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
open Ruler (frame add)
open Stop (odd)

/-- Round the half-length up to an odd track size. Neighboring
indices can share the same rays, including the 3-to-4 switch. -/
def size (m : Nat) := 2*((5*m+3)/8)+1
def sheet (m : Nat) := layout (size m)
def period (m : Nat) := (sheet m).period 0
def finish (m : Nat) := (sheet m).finish 0
def start (m : Nat) := (sheet m).start 0
def lag (m : Nat) := Stop.Wave.lag (sheet m)

theorem least {n i : Nat} (l : 5≤i) (g : n≤Growth.size i) : index n≤i := by
  suffices ∀ k, trial n k≤i from this _
  intro k
  induction k with
  | zero => exact l
  | succ k ih =>
    rw [trial]
    split
    · exact ih
    have b := (search n k).2
    have a : trial n k≠i := by intro e;rw [←e] at g;contradiction
    omega

theorem ordered {m n : Nat} (h : m≤n) : period m≤period n := by
  change 1*2^index (2*size m)≤1*2^index (2*size n)
  rw [Nat.one_mul,Nat.one_mul]
  apply Nat.pow_le_pow_right (by decide)
  have g := enough (2*size n)
  exact least g.1 (Nat.le_trans (by unfold size;omega) g.2)

theorem limits {m : Nat} (_h : 0<m) :
    0<start m ∧ start m+length m≤finish m ∧ start m+2*m+1≤finish m ∧
      finish m<period m ∧ 0<lag m ∧ lag m≤2*period m := by
  let q := sheet m
  have a : finish m=start m+2*size m := q.size 0
  have f : 0<start m := (q.bounds 0).1
  have g : finish m<period m := (q.bounds 0).2.2
  have u : q.d.finish 1<q.d.period 1 := (q.d.bounds 1).2.2
  have e : q.d.period 1=2*period m := q.d.double 0
  change _ ∧ _ ∧ _ ∧ _ ∧ 0<q.d.finish 1-finish m+1 ∧ q.d.finish 1-finish m+1≤_
  unfold size length at *
  omega

def Place.left : Place → Nat
  | .out m k => length m-k
  | .back _ v => v

def age (p : Place) := finish p.mass-p.left
def low (m : Nat) := (6*m-1)*period m
def base (p : Place) :=
  if p.side then low p.mass else 6*p.mass*period p.mass
def time (p : Place) := base p+age p
def row (p : Place) := frame Rule30.Counter.one (time p)
def cost (p : Place) := time (next p)-time p

theorem mass {p : Place} (h : Valid p) : 0<p.mass := by
  cases p <;> exact h.1

theorem window {p : Place} (h : Valid p) :
    start p.mass≤age p ∧ age p≤finish p.mass ∧ p.left≤finish p.mass ∧
      (age p=finish p.mass ↔ p.left=0) := by
  have a := limits (mass h)
  have b : start p.mass+p.left≤finish p.mass := by
    cases p with
    | out m k =>
      exact Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) _) a.2.1
    | back m v =>
      have e := h.2
      change start m+v≤finish m
      simp only [Place.mass] at a
      omega
  unfold age
  omega

theorem split_time {m : Nat} (h : 0<m) :
    6*m*period m=low m+period m := by
  rw [low,←Nat.succ_mul,show (6*m-1).succ=6*m by omega]

theorem interval {p : Place} (h : Valid p) :
    low p.mass<time p ∧ time p<low p.mass+2*period p.mass := by
  have a := limits (mass h)
  have b := window h
  rw [time,base,split_time (mass h)]
  split <;> omega

theorem separated {m n : Nat} (h : m<n) :
    low m+5*period m≤low n := by
  rw [low,low,←Nat.add_mul]
  exact Nat.mul_le_mul (by omega) (ordered (by omega))

theorem room {m : Nat} (h : 0<m) (b : Bool) : Valid (returnTo m b) := by
  cases b <;> simp [returnTo,Valid,h]

theorem relay {m : Nat} (h : 0<m) :
    time (test m)+lag m<time (returnTo (grow m) (odd m)) := by
  have b : Valid (test m) := ⟨h,Nat.le_refl _⟩
  have g := larger h
  have k := separated g
  have c := (interval b).2
  have d := (interval (room (Nat.lt_trans h g) (odd m))).1
  change time (test m)<low m+2*period m at c
  change low (grow m)<time (returnTo (grow m) (odd m)) at d
  have a := limits h
  omega

theorem progress {p : Place} (h : Valid p) : time p<time (next p) := by
  have a := limits (mass h)
  cases p with
  | out m k =>
    simp only [Place.mass] at a
    by_cases e : k=length m
    · rw [next,if_pos e,e]
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (relay h.1)
    have u := h.2
    simp only [next,if_neg e,time,age,base,Place.mass,Place.side,Place.left]
    omega
  | back m v =>
    simp only [Place.mass] at a
    have u := h.2
    by_cases e : v=0
    · simp only [e,next,if_pos,entry,time,base,Place.side,Place.mass,age,Place.left,
        split_time h.1,Bool.false_eq_true,if_false]
      omega
    simp only [next,if_neg e,time,base,Place.side,Place.mass,age,Place.left]
    omega

theorem step {p : Place} (h : Valid p) :
    0<cost p ∧ time p+cost p=time (next p) ∧ frame (row p) (cost p)=row (next p) := by
  have a := progress h
  have b : time p+cost p=time (next p) := Nat.add_sub_of_le (Nat.le_of_lt a)
  exact ⟨Nat.sub_pos_of_lt a,b,by rw [row,←add,b,row]⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
