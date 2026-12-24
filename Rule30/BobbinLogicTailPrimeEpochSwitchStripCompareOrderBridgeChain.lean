import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeRoute

/-! A finite chain can have any number of independently programmed
links. The initial row is a concatenation of regions prepared without
knowing any of the transmitted bits. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge
open Carrier (Agree ray)

structure Station where
  distance : Nat
  program : List Cell
  bit : Bool

def outlet (p : Port) (a : Station) := (route p a.distance).next a.program

def append (p : Port) (x : Row) (a : Station) :=
  (route p a.distance).attach a.program a.bit x

def last : Port → List Station → Port
  | p,[] => p
  | p,a::as => last (outlet p a) as

def assemble : Port → Row → List Station → Row
  | _,x,[] => x
  | p,x,a::as => assemble (outlet p a) (append p x a) as

def offset : Port → List Station → Int
  | _,[] => 0
  | p,a::as => offset (outlet p a) as+gap p a.distance

def result : Bool → List Station → Bool
  | q,[] => q
  | q,a::as => result (eval q a.program) as

theorem later (p : Port) (a : Station) : p.time+5≤(outlet p a).time := by
  change p.time+5≤p.time+5*loops p a.distance+(start a.program).time
  unfold loops
  omega

theorem nonneg (p : Port) (as : List Station) : 0≤offset p as := by
  induction as generalizing p with
  | nil => exact Int.le_refl 0
  | cons a as ih =>
    rw [offset]
    have g := long p a.distance
    have b := ih (outlet p a)
    omega

theorem written {p : Port} {x : Row} {q : Bool} (h : p.sends x q) (a : Station) :
    Latch.ready ((outlet p a).atRow (append p x a)) (eval q a.program) a.bit :=
  Channel.reload (delivered h a.distance) a.program a.bit

theorem linked {p : Port} {x : Row} {q : Bool} (h : p.sends x q) (as : List Station) :
    (last p as).sends (assemble p x as) (result q as) := by
  induction as generalizing p x q with
  | nil => exact h
  | cons a as ih => exact ih (written h a).1

theorem split (p : Port) (x : Row) (as bs : List Station) :
    assemble p x (as++bs)=assemble (last p as) (assemble p x as) bs := by
  induction as generalizing p x with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append,assemble,assemble,last]
    exact ih _ _

theorem kept (p : Port) (x : Row) (as : List Station) (t : Nat) (j : Int)
    (l : t≤p.time+5) (b : 0<j) :
    ray (assemble p x as) t (offset p as+j)=ray x t j := by
  induction as generalizing p x j with
  | nil => rw [assemble,offset,Int.zero_add]
  | cons a as ih =>
    have g := long p a.distance
    have f := later p a
    rw [assemble,offset,Int.add_assoc,ih _ _ _ (by omega) (by omega)]
    exact Channel.same (route p a.distance) _ _ _ _ _
      (by change 2*↑t<gap p a.distance+j;omega)

theorem copied (p : Port) (x : Row) (as : List Station) (j : Int) (l : 0<j) :
    assemble p x as (offset p as+j)=x j := by
  have h := kept p x as 0 j (by omega) l
  simpa only [ray,Int.natCast_zero,Int.sub_zero,Rule30.run] using h

theorem isolated (p : Port) (x y : Row) (as : List Station) (i : Int)
    (h : x (i-offset p as)=y (i-offset p as)) :
    assemble p x as i=assemble p y as i := by
  induction as generalizing p x y i with
  | nil =>
    rw [offset,Int.sub_zero] at h
    exact h
  | cons a as ih =>
    rw [assemble,assemble]
    apply ih
    by_cases b : i-offset (outlet p a) as≤0
    · exact Channel.shared _ _ _ _ _ _ b
    rw [append,append,Channel.copy _ _ _ _ _ (by omega),Channel.copy _ _ _ _ _ (by omega)]
    rw [offset,←Int.sub_sub] at h
    exact h

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge
