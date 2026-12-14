import Rule30.ForwardCarryGate

/-!
Use a single 38-cell program and all sufficiently large powers of two.
The first new one at each power gives a ray with that antiperiod. The
empty interval needed by its receiver reappears at every multiple of
the power, at both phases of that ray.
-/
namespace Rule30.ForwardCarry
open RingScan ForwardReach
open ForwardWall (Through Edge seek found)

def seed (y : Bool) := program y true

def exponent (i : Nat) := i+12840

def period (i : Nat) := 2^exponent i

def width (i : Nat) := 37+2*period i

def first (y : Bool) (i : Nat) :=
  seek (steps (seed y) (period i)) (exponent i) (width i-exponent i)

def station (y : Bool) (i : Nat) : Gate := ⟨first y i-1⟩

def rowAt (x : Tape) (i k : Nat) := steps x (period i*k)

structure Difference (x z : Tape) (g : Gate) : Prop where
  before : Through x z g.d
  bit : x g.site=(!z g.site)

variable {x z : Tape} {g : Gate} {i j k : Nat} {y : Bool}

theorem long (i : Nat) : i+12840<period i := Nat.lt_two_pow_self

theorem double (i : Nat) : period (i+1)=period i+period i := by
  rw [period,show exponent (i+1)=exponent i+1 by unfold exponent;omega,
    Nat.pow_succ,Nat.mul_two]
  rfl

theorem multiple16 (i : Nat) : period i%16=0 := by
  rw [period,show exponent i=4+(exponent i-4) by unfold exponent;omega,Nat.pow_add]
  exact Nat.mul_mod_right _ _

theorem fresh (y : Bool) (i : Nat) :
    let v := steps (seed y) (period i)
    exponent i≤first y i ∧ first y i+4255≤width i ∧
    v (first y i)=true ∧ Through v (seed y) (first y i-1) := by
  let v := steps (seed y) (period i)
  have h := long i
  have big : exponent i+4255≤width i := by unfold exponent width;omega
  have e : Edge (seed y) 37 := program_edge y true
  have w := (program_leads y true).travel e (period i)
  have u : flow (launchWord y true) (period i)=ForwardReach.signal true := by
    rw [settled (launch_warm _ _).2.1 _ (by omega),ForwardReach.signal,wave,wave,Nat.add_mod,multiple16]
    simp
  rw [u] at w
  have mark : v (width i-4255)=true :=
    (w.bit 4255 (by decide) (show 4255≤width i by omega)).trans (tap true).2
  obtain ⟨a,b,c,d⟩ := found v (exponent i) (width i-exponent i)
    (by rw [Nat.add_sub_of_le (by omega)];exact (e.march _).bit)
  change exponent i≤first y i at a
  change ∀ j, exponent i≤j → j<first y i → v j=false at d
  refine ⟨a,?_,c,?_⟩
  · by_cases z : width i-4255<first y i
    · exact False.elim (Bool.false_ne_true ((d _ (by omega) z).symm.trans mark))
    omega
  intro j l
  by_cases r : j<exponent i
  · have p := cyclic (seed y) 0 (exponent i) j r
    rw [Nat.zero_add,steps] at p
    exact p
  unfold exponent at a r
  exact (d j (Nat.le_of_not_gt r) (by omega)).trans (e.after _ (by omega)).symm

theorem location (y : Bool) (i : Nat) :
    (station y i).site=first y i ∧ i+12839≤(station y i).d ∧
    (station y i).use<period i := by
  obtain ⟨a,b,_⟩ := fresh y i
  have c := (station y i).order.2.2
  have j : (station y i).load=(first y i-1-37-1)/2 := rfl
  unfold exponent at a
  unfold width at b
  refine ⟨?_,?_,by omega⟩
  · change first y i-1+1=first y i;omega
  change i+12839≤first y i-1
  omega

theorem initial (y : Bool) (i : Nat) :
    Difference (steps (seed y) (period i)) (seed y) (station y i) := by
  obtain ⟨a,_,c,d⟩ := fresh y i
  refine ⟨d,?_⟩
  unfold exponent at a
  rw [(location y i).1,c,seed,(program_edge y true).after _ (by omega)]
  rfl

theorem Difference.next (h : Difference x z g) : Difference (push x) (push z) g := by
  refine ⟨h.before.time 1,?_⟩
  obtain ⟨d⟩ := g
  obtain ⟨a,b⟩ := h
  change x (d+1)=(!z (d+1)) at b
  change push x (d+1)=(!push z (d+1))
  cases d with
  | zero =>
    rw [push,push,b,a 0 (Nat.le_refl _),Bool.not_xor]
  | succ d =>
    change Through x z (d+1) at a
    rw [push,push,b,a (d+1) (by omega),a d (by omega),Bool.not_xor]

theorem Difference.time (h : Difference x z g) (t : Nat) :
    Difference (steps x t) (steps z t) g := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.next

theorem antiperiod (y : Bool) (i t : Nat) :
    Difference (steps (seed y) (t+period i)) (steps (seed y) t) (station y i) := by
  rw [Nat.add_comm,steps_add]
  exact (initial y i).time t

theorem increases (y : Bool) (i : Nat) :
    (station y i).site≤(station y (i+1)).d := by
  have a := initial y i
  have b := antiperiod y i (period i)
  rw [←double] at b
  have c := initial y (i+1)
  have same : Through (steps (seed y) (period (i+1))) (seed y) (station y i).site := by
    intro k h
    by_cases p : k=(station y i).site
    · rw [p,b.bit,a.bit,Bool.not_not]
    unfold Gate.site at h p
    exact (b.before k (by omega)).trans (a.before k (by omega))
  by_cases t : (station y (i+1)).site≤(station y i).site
  · have bad := (same _ t).symm.trans c.bit
    exact False.elim ((show ∀ w : Bool,w≠(!w) by decide) _ bad)
  unfold Gate.site at t
  unfold Gate.site
  omega

theorem higher (y : Bool) (e : i<j) : (station y i).site≤(station y j).d := by
  induction e with
  | refl => exact increases _ _
  | @step n _ ih =>
    change _≤(station y (n+1)).d
    have a := increases y n
    unfold Gate.site at a
    omega

theorem advance (x : Tape) (i k : Nat) :
    rowAt x i (k+1)=steps (rowAt x i k) (period i) := by
  rw [rowAt,Nat.mul_succ,steps_add]
  rfl

theorem again (y : Bool) (i k : Nat) :
    Difference (rowAt (seed y) i (k+1)) (rowAt (seed y) i k) (station y i) := by
  rw [rowAt,Nat.mul_succ]
  exact antiperiod _ _ _

theorem launch (y : Bool) (i k : Nat) :
    Launch (rowAt (seed y) i k) (station y i) y true := by
  have bound := (location y i).2.1
  induction k with
  | zero =>
    refine ⟨by omega,?_⟩
    rw [rowAt,Nat.mul_zero,steps]
    exact fun _ _ => rfl
  | succ k ih => exact ih.copy (again _ _ _).before

theorem odd (y : Bool) (i k : Nat) :
    rowAt (seed y) i k (station y i).site=decide (k%2=1) := by
  induction k with
  | zero =>
    have h := (location y i).2.1
    rw [rowAt,Nat.mul_zero,steps]
    exact (program_edge y true).after _ (by unfold Gate.site;omega)
  | succ k ih =>
    rw [(again y i k).bit,ih]
    by_cases p : k%2=1
    · simp [p,show ¬(k+1)%2=1 by omega]
    simp [p,show (k+1)%2=1 by omega]

end Rule30.ForwardCarry
