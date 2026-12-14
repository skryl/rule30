import Rule30.WatchHeadSplitAddress
import Rule30.Plan.Packed

/-!
A literal conserved total on the returning right header. The same
blank exteriors work for all widths, totals, countdowns and high words.
-/
namespace Rule30.HeadSplit
open HeadContact
open Ruler (frame)
open Plan.Packed (pack pack_bit)

def header (k s : Nat) : Row := fun j =>
  if j=0 ∨ j=k+1 then true else
  if 0<j ∧ j≤k then s.testBit (j-1).toNat else false

theorem above (k s : Nat) (j : Int) (h : k+1<j) : header k s j=false := by
  rw [header,if_neg (by omega),if_neg (by omega)]

def bare (k s : Nat) : Train where
  seed := header k s
  site := 0
  period := HeadBoundary.power (k+2)
  active := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  start := by
    constructor
    · simp [header]
    intro i hi
    rw [header,if_neg (by omega),if_neg (by omega)]
  ready := by
    intro i hi
    have h := HeadBoundary.returns (x:=header k s) (j:=0) (k+2)
      (fun j hj => above _ _ j (by omega)) 0 i hi
    simpa only [Nat.zero_add,Int.natCast_zero,Int.add_zero,run] using h

theorem bare_period {k : Nat} (pos : 0<k) (s : Nat) : (bare k s).period=size k := by
  change HeadBoundary.power (k+2)=size k
  rw [HeadBoundary.power,show k+2-3=k-1 by omega,size]
  rw [←Nat.pow_succ',show (k-1).succ=k by omega]

/-- Skipping an even number of launches preserves every tap position.
This gives enough literal time to finish the first two high writes
before the next command, at every width. -/
def slow (e : Train) (m : Nat) : Train where
  seed := e.seed
  site := e.site
  period := e.period*(2*m+1)
  active := Nat.mul_pos e.active (by omega)
  start := e.start
  ready := e.reset _

theorem same_distance (e : Train) (m i : Nat) :
    (slow e m).distance i=e.distance i := by
  have t : (slow e m).phase (2^i*(2*0+1))=e.phase (2^i*(2*m+1)) := by
    change frame e.seed (e.period*(2*m+1)*(2^i*(2*0+1)))=_
    rw [show 2*0+1=1 by decide,Nat.mul_one,Nat.mul_assoc,
      Nat.mul_comm (2*m+1) (2^i)]
    rfl
  have a := (slow e m).stop i 0
  rw [t] at a
  exact Stops.unique (Nat.lt_of_le_of_lt (Nat.zero_le _) ((slow e m).bounds i).1)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (e.bounds i).1) a (e.stop i m)

def source (k s : Nat) := slow (bare k s) (size k)

theorem period {k : Nat} (pos : 0<k) (s : Nat) :
    (source k s).period=size k*(2*size k+1) := by
  change (bare k s).period*(2*size k+1)=_
  rw [bare_period pos]

theorem early {k i : Nat} (s : Nat) (h : i≤k+1) :
    (source k s).duration i < (source k s).period := by
  let e := bare k s
  have u := (e.timely i).2.1
  have d : 2^i ≤ 2*size k := by
    rw [size,←Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) h
  have p : e.spacing i < e.period*(2*size k+1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le d) e.active
  have q : (source k s).duration i = e.duration i := by
    rw [Train.duration,source,same_distance]
    rfl
  rw [q]
  exact Nat.lt_of_le_of_lt u p

theorem data (k s n : Nat) (j : Int) (hj : 0≤j) :
    (source k s).install n j = header k s j :=
  (source k s).reset _ j hj

theorem endpoints (k s n : Nat) :
    let x := (source k s).install n
    x 0=true ∧ x (k+1)=true ∧ x (-2*↑((source k s).period*(n+1):Nat))=true := by
  dsimp only
  rw [data _ _ _ _ (by omega),data _ _ _ _ (by omega)]
  refine ⟨by simp [header],by simp [header],?_⟩
  let e := source k s
  let t := e.period*(n+1)
  change run e.seed t (-2*(t:Int)+t) = true
  rw [show -2*(t:Int)+t=e.site-t by change -2*(t:Int)+t=0-t;omega]
  exact (e.start.after t).1

theorem finite (k s n : Nat) (j : Int)
    (out : j < -2*↑((source k s).period*(n+1):Nat) ∨ k+1<j) :
    (source k s).install n j=false := by
  rcases out with a|a
  · let e := source k s
    let t := e.period*(n+1)
    change (j:Int) < -2*(t:Int) at a
    exact (e.start.after t).2 (j+t) (by change j+(t:Int)<0-(t:Int);omega)
  rw [data _ _ _ _ (by omega),above _ _ _ a]

def total (k : Nat) (x : Row) := pack (fun i => x (i+1)) k

theorem total_header {k s : Nat} (sm : s<size k) : total k (header k s)=s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [total,pack_bit]
  by_cases a : i<k
  · rw [decide_eq_true a,Bool.true_and,header,if_neg (by omega),if_pos (by omega),
      show (↑i+1-(1:Int)).toNat=i by omega]
  have q : s < 2^i := Nat.lt_of_lt_of_le sm (Nat.pow_le_pow_right (by decide) (by omega))
  rw [decide_eq_false a,Bool.false_and,Nat.testBit_lt_two_pow q]

theorem total_read {k s : Nat} (sm : s<size k) (n : Nat) :
    total k ((source k s).install n) = s := by
  have u : (fun i : Nat => (source k s).install n (i+1)) =
      fun i : Nat => header k s (i+1) := by
    funext i
    exact data _ _ _ _ (by omega)
  rw [total,u]
  exact total_header sm

end Rule30.HeadSplit
