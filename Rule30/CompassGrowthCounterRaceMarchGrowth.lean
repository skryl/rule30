import Rule30.CompassGrowthCounterRaceMarchHistory

/-!
Every doubling and return on the original unedited orbit,
including the intermediate unit debits and increments. The
dates and amounts here are predictions about the observer,
whose transition does not take them as arguments.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March

variable {x y t q i : Nat} {f : Bool}

theorem westVisit (v : Visit x y t (westAt f q 0) (west f q 0)) (l : i≤units f q) :
    Visit x y (t+spent f i) (westAt f q i) (west f q (spent f i)) := by
  induction i with
  | zero => rwa [show spent f 0=0 by cases f <;> rfl]
  | succ i ih =>
    have h : i<units f q := by omega
    have a := (ih (by omega)).step (fun e => by cases e) (decrement h) (western h)
    have b := a.step (fun e => by cases e) (grantY f q i) (westernOne _ _ _ _)
    have c := b.step (fun e => by cases e) (grantY2 f q i) (westernTwo _ _ _ _)
    have g := span f i
    rwa [show t+spent f i+1+1+(cost f-2)=t+spent f (i+1) by omega] at c

theorem eastStart (v : Visit x y t (westAt f q 0) (west f q 0)) :
    Visit x y (t+572*q+13) (eastAt (units f q) 0) (east (units f q) 0) := by
  have a := (westVisit v (Nat.le_refl _)).step (fun e => by cases e)
    (beginEast f q) (westernEnd _ _ _)
  rwa [total] at a

theorem eastVisit (v : Visit x y t (eastAt q 0) (east q 0))
    (a : Ready (run (physical x y) t) 0) (l : i≤q) :
    Visit x y (t+286*i) (eastAt q i) (east q (286*i)) := by
  induction i with
  | zero => exact v
  | succ i ih =>
    have h : i<q := by omega
    have g := a.east i
    rw [←run_add] at g
    have b := (ih (by omega)).step (fun e => by cases e) (takeOne h) (eastern (pairs g h).1)
    have c := b.step (fun e => by cases e) (takeTwo h) (paired g h)
    have d := c.step (fun e => by cases e) (grantX q i) (easternOne _ _ _)
    have u := d.step (fun e => by cases e) (grantX2 q i) (easternTwo _ _ _)
    rwa [show t+286*i+1+1+1+283=t+286*(i+1) by omega] at u

def size (q : Nat) : Nat → Nat
  | 0 => q
  | j+1 => 2*size q j

def epoch (x q : Nat) : Nat → Nat
  | 0 => testX x+286*q+572*q+13
  | j+1 => epoch x q j+286*size q j+9+572*size q j+13

def endpoint (x q j : Nat) := epoch x q j+286*size q j

theorem amount (q j : Nat) : size q j=q*2^j := by
  induction j with
  | zero => simp [size]
  | succ j ih => rw [size,ih,Nat.pow_succ,Nat.mul_comm 2,Nat.mul_assoc]

theorem epoch_eq (x q j : Nat) :
    epoch x q j=858*x+65+858*size q j+22*j := by
  induction j with
  | zero => rw [epoch,size];unfold testX;omega
  | succ j ih => rw [epoch,ih,size];omega

theorem endpoint_eq (x q j : Nat) :
    endpoint x q j=858*x+65+1144*(q*2^j)+22*j := by
  rw [endpoint,epoch_eq,amount]
  omega

theorem late (x q j : Nat) : j≤epoch x q j := by
  induction j with
  | zero => omega
  | succ j ih => rw [epoch];omega

theorem growing (h : x<y) (j : Nat) :
    Visit x y (epoch x (y-x) j) (eastAt (size (y-x) j) 0) (east (size (y-x) j) 0) ∧
      Ready (run (physical x y) (epoch x (y-x) j)) 0 := by
  induction j with
  | zero =>
    refine ⟨eastStart (crossing h),?_⟩
    rw [epoch,Nat.add_assoc _ _ 13,run_add]
    exact (firstWest h).shift (by omega)
  | succ j ih =>
    obtain ⟨v,a⟩ := ih
    have g := a.east (size (y-x) j)
    rw [←run_add] at g
    have u := (eastVisit v a (Nat.le_refl _)).step (fun e => by cases e)
      (again _) (easternEnd g _)
    refine ⟨eastStart u,?_⟩
    rw [epoch]
    simp only [Nat.add_assoc]
    rw [run_add]
    exact a.shift (by omega)

theorem returned (h : x<y) (j : Nat) :
    Visit x y (endpoint x (y-x) j)
        (eastAt (size (y-x) j) (size (y-x) j))
        (east (size (y-x) j) (286*size (y-x) j)) ∧
      Beacon.Marker (run (physical x y) (endpoint x (y-x) j)) 0 := by
  obtain ⟨v,a⟩ := growing h j
  refine ⟨eastVisit v a (Nat.le_refl _),?_⟩
  rw [endpoint,run_add]
  exact a.east _

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
