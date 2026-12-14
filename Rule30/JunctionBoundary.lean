import Rule30.JunctionOutcome
import Rule30.RaySupply

/-!
Use a copy of the comparing row with a programmed continuation
farther left. At the first encounter, if k ≤ n, the two boundary
columns continue to be independent of n until the equality bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Junction
open Ruler
open Motion (Tape Left)

def readTime (k : Nat) := 4141*k+4

def supplyAt (k : Nat) : RaySupply.Supply :=
  ⟨leftSite k,readTime k,fun t => !(stock t (leftSite k)),fun t => stock t (leftSite k+1)⟩

variable {x : Row} {n k t : Nat} {b : Fin 3}

private theorem early (h : k≤n) (lt : t<4141*k) :
    frame (input k n) t (leftSite k)= !(stock t (leftSite k)) ∧
    frame (input k n) t (leftSite k+1)=stock t (leftSite k+1) := by
  have d := Ruler.front (flipped k n) t
  have q := ((prepared n).left (101*k)).2 t (by omega)
  rw [Nat.zero_add] at q
  have e := d.1
  have a := q (leftSite k) (by unfold leftSite;omega)
  rw [a] at e
  refine ⟨?_,(d.2 _ (by omega)).trans (q _ (by unfold leftSite;omega))⟩
  generalize frame (input k n) t (leftSite k)=u at e ⊢
  generalize stock t (leftSite k)=v at e ⊢
  cases u <;> cases v <;> first | rfl | contradiction

private theorem contact (m : report x b) (hb : b=0 ∨ b=1) (lt : t<4) :
    frame x t (-1)= !(stock t (-1)) ∧ frame x t 0=stock t 0 := by
  have e₀ := predict (m:=t) (w:=code b) (j:= -1) (y:=x)
    (fun i hi => m ⟨i,by omega⟩)
  have e₁ := predict (m:=t) (w:=code b >>> 1) (j:=0) (y:=x) (by
    intro i hi
    have a := m ⟨1+i,by omega⟩
    dsimp only [watch] at a
    rwa [Nat.testBit_shiftRight,show (0:Int)+i= -1+↑(1+i:Nat) by omega])
  have test (a : Fin 3) (r : Fin 4) : a=0 ∨ a=1 →
      (evolve (code a) r.val).testBit 0= !(stock r.val (-1)) ∧
      (evolve (code a >>> 1) r.val).testBit 0=stock r.val 0 := by
    decide +revert +kernel
  rw [e₀,e₁]
  exact test _ ⟨t,lt⟩ hb

private theorem local_frame (x : Row) (k t : Nat) (j : Int) :
    frame x (4141*k+t) (j-4141*k)=frame (run x (4141*k)) t j := by
  rw [frame,run_add,frame]
  congr 1
  omega

theorem boundary (h : k≤n) : (supplyAt k).Boundary (input k n) := by
  intro t lt
  change t<4141*k+4 at lt
  by_cases e : t<4141*k
  · exact early h e
  have ready := (first (prepared n) (flipped k n)).2
  rw [time,Nat.min_eq_left h] at ready
  have ok : verdict k n=0 ∨ verdict k n=1 := by
    unfold verdict
    split
    · exact Or.inl rfl
    right
    rw [if_pos (by omega)]
  let d := t-4141*k
  have p := contact ready ok (t:=d) (by dsimp [d];omega)
  dsimp only [supplyAt,leftSite]
  rw [show t=4141*k+d by dsimp [d];omega,show -1-(4141:Int)*k+1=0-4141*k by omega,
      local_frame,local_frame,p.1,p.2]
  have ph (j : Int) : stock (4141*k+d) (j-4141*k)=stock d j := by
    rw [stock,stock]
    apply bit.same
    omega
  rw [ph,ph]
  exact ⟨rfl,rfl⟩

def wired (k n : Nat) (w : Tape) := (supplyAt k).load (input k n) w

theorem wired.difference (k n : Nat) (w : Tape) :
    Rightmost (wired k n w) (westRow n) (leftSite k) := by
  have u := flipped k n
  have same (j : Int) (lo : leftSite k≤j) : wired k n w j=input k n j :=
    if_neg (show ¬j<(supplyAt k).ray by exact Int.not_lt.mpr lo)
  exact ⟨by rw [same _ (by omega)];exact u.1,
    fun i hi => (same _ (by omega)).trans (u.2 i hi)⟩

theorem wired.supply (h : k≤n) (w : Tape) :
    Left (run (wired k n w) (readTime k)) 2 w := by
  have p := RaySupply.Supply.deliver (boundary h) w
  rwa [show (supplyAt k).ray+↑(supplyAt k).ticks-1=2 by
    dsimp [supplyAt,leftSite,readTime];omega] at p

theorem wired.output (h : k≤n) (w : Tape) :
    run (wired k n w) (readTime k) 3=decide (k=n) := by
  have r := (compare (prepared n) (wired.difference k n w)).2.2
  rwa [time,Nat.min_eq_left h] at r

end Rule30.Rotor.Front.Pair.Compass.Junction
