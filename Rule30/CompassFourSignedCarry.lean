import Rule30.CompassFourScreen

/-!
Each power-of-two number of complete controller returns changes
a fresh ray. A finite check on the period-155 rail gives a search
bound. The selected ray and the recurrence law hold at every
depth without any externally prescribed boundary data.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Signed.Scan
open Ruler
open Quick.Decade (column periodic)

def interval (i : Nat) := 8192*2^i

private def residues :=
  [132,264,218,126,252,194,78,156,2,4,8,16,32,64,128,256,202,94,188,66]

private theorem possible (i : Nat) : interval i%310 ∈ residues := by
  have closed : ∀ n∈residues, n*2%310∈residues := by decide +kernel
  induction i with
  | zero => decide
  | succ i ih =>
    have e : interval (i+1)=interval i*2 := by
      rw [interval,interval,Nat.pow_succ,← Nat.mul_assoc]
    rw [e,Nat.mul_mod]
    exact closed _ ih

private def gap (r : Nat) :=
  if Quick.Decade.ground r 1≠Quick.Decade.ground 0 ((r+1)%155) then 1
  else if Quick.Decade.ground r 7≠Quick.Decade.ground 0 ((r+7)%155) then 7 else 11

private theorem witness : ∀ r∈residues,
    Quick.Decade.ground r (gap r)≠Quick.Decade.ground 0 ((r+gap r)%155) := by
  decide +kernel

def bound (i : Nat) := interval i+gap (interval i%310)

theorem short (i : Nat) : bound i≤interval i+11 := by
  unfold bound gap
  split
  · omega
  split <;> omega

theorem difference (i : Nat) :
    frame base (interval i) (site (bound i))≠base (site (bound i)) := by
  let t := interval i
  let r := t%310
  have reduce (k : Nat) : Quick.Decade.ground 0 k=Quick.Decade.ground 0 (k%155) := by
    rw [← tape.bit,← tape.bit]
    unfold Period.read
    congr 1
    apply Fin.ext
    simp only [tape,List.length_ofFn,Nat.mod_mod]
  have e : site (bound i)= -1-↑(t+gap r:Nat) := rfl
  have h := base.west (t+gap r)
  rw [frame,e,show (-1:Int)-↑(t+gap r:Nat)+↑(interval i)= -1-↑(gap r) by unfold t;omega,
    stable,h,reduce (t+gap r),show (t+gap r)%155=(r+gap r)%155 by unfold r;omega]
  have b : Quick.Decade.ground (interval i) (gap r)=Quick.Decade.ground r (gap r) := by
    unfold Quick.Decade.ground Quick.Decade.field
    rw [show interval i%10=r%10 by unfold r t;omega]
  rw [b]
  exact witness _ (possible i)

def changed (i d : Nat) := frame base (interval i) (site d) ^^ base (site d)
def index (i : Nat) := Odometer.first (changed i) (bound i)
def ray (i : Nat) := site (index i)

theorem near (i : Nat) : index i≤bound i := (Odometer.first_spec ..).1

theorem edge (i : Nat) : Rightmost (frame base (interval i)) base (ray i) := by
  obtain ⟨_,prior,last⟩ := Odometer.first_spec (changed i) (bound i)
  constructor
  · intro e
    have a : changed i (index i)=false := by unfold ray at e;simp [changed,e]
    unfold ray at e
    rw [show index i=bound i from last a] at e
    exact difference i e
  intro j hj
  by_cases pos : 0≤j
  · exact Screen.ready.agree (Screen.reset ready (2^i)) _ pos
  have h := prior (-1-j).toNat (by unfold ray index site at hj;omega)
  simpa [changed,Odometer.blank,show site (-1-j).toNat=j by unfold site;omega] using h

theorem shift (i t : Nat) :
    Rightmost (frame base (interval i+t)) (frame base t) (ray i) := by
  rw [add]
  exact front (edge i) t

theorem scaled (i k : Nat) : interval (i+k)=interval i*2^k := by
  rw [interval,interval,Nat.pow_add,← Nat.mul_assoc]

theorem grows (i : Nat) : ray (i+1)<ray i := by
  have x := edge i
  have y := shift i (interval i)
  have z := edge (i+1)
  rw [scaled,show 2^1=2 by decide,Nat.mul_two] at z
  by_cases lt : ray i<ray (i+1)
  · exact False.elim (z.1 ((y.2 _ lt).trans (x.2 _ lt)))
  by_cases eq : ray (i+1)=ray i
  · rw [eq] at z
    exact False.elim (z.1 ((show ∀ a b c : Bool, a≠b → b≠c → a=c by decide)
      _ _ _ y.1 x.1))
  omega

theorem distant (i : Nat) : ray i≤ -1-(i:Int) := by
  induction i with
  | zero => unfold ray site;omega
  | succ i ih => have := grows i;omega

theorem falling {i j : Nat} (h : i<j) : ray j<ray i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have g := grows j
    by_cases u : i=j
    · rwa [u]
    have := ih (by omega)
    omega

def group (i n : Nat) := frame base (interval i*n)

theorem group.zero (i : Nat) : group i 0=base := by rw [group,Nat.mul_zero,origin]

theorem group.ready (i n : Nat) : Ready (group i n) Counter.key start := by
  rw [group,interval,Nat.mul_assoc]
  exact Screen.reset Signed.ready _

theorem group.add (i m n : Nat) : frame (group i m) (interval i*n)=group i (m+n) := by
  rw [group,group,Nat.mul_add,Ruler.add]

theorem digit (i n k : Nat) :
    Rightmost (group i (n+2^k)) (group i n) (ray (i+k)) := by
  rw [group,group,Nat.mul_add,← scaled,Nat.add_comm]
  exact shift _ _

theorem preserve (i n k m : Nat) :
    ∀ j>ray (i+k), group i (n+2^k*m) j=group i n j := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro j hj
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ((digit i _ k).2 _ hj).trans (ih _ hj)

theorem odd (i n k m : Nat) :
    Rightmost (group i (n+2^k*(2*m+1))) (group i n) (ray (i+k)) := by
  rw [Nat.mul_add (2^k) (2*m) 1,Nat.mul_one,← Nat.mul_assoc (2^k),← Nat.pow_succ,
    Nat.add_comm (2^(k+1)*m),← Nat.add_assoc]
  have p := preserve i (n+2^k) (k+1) m
  have lo : ray (i+(k+1))<ray (i+k) := falling (by omega)
  have h := digit i n k
  constructor
  · rw [p _ lo]
    exact h.1
  intro j hj
  exact (p _ (by omega)).trans (h.2 _ hj)

end Rule30.Rotor.Front.Pair.Compass.Four.Signed.Scan
