import Rule30.WatchHeadCanalUnison

/-! Each fixed site stabilizes in the nested finite translations.
The resulting computable western half has no assumed periodicity. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
open Fast (Clock)
open Ruler (frame)

variable (q : Clock)

theorem depth (k : Nat) : q.tap k≤q.d-↑k := by
  induction k with
  | zero => unfold Clock.tap;omega
  | succ k ih => have h := q.decrease k
                 omega

def field (i : Int) := q.row (offset q (q.d-i).toNat) i

theorem stable (n : Nat) (i : Int) (l : q.tap (n+1)<i) :
    field q i=q.row (offset q n) i := by
  rw [field]
  by_cases h : n≤(q.d-i).toNat
  · exact settled q h i l
  have b := depth q ((q.d-i).toNat+1)
  exact (settled q (show (q.d-i).toNat≤n by omega) i (by omega)).symm

theorem high (i : Int) (l : q.d≤i) : field q i=q.x i :=
  q.fixed _ _ l

theorem valid (k : Nat) :
    Rightmost (frame (field q) (q.P*2^k)) (field q) (q.tap k) := by
  have h (i : Int) (l : q.tap k≤i) := stable q k i (Int.lt_of_lt_of_le (q.decrease k) l)
  have s := q.front (offset q k) k
  rw [q.add] at s
  constructor
  · rw [Ruler.same h _ _ (by omega),h _ (by omega)]
    exact s.1
  intro i l
  rw [Ruler.same h _ _ (by omega),h _ (by omega)]
  exact s.2 i l

def limit : Clock where
  x := field q
  d := q.d
  P := q.P
  E := 0
  B := q.distance
  H i l := by rw [Ruler.same (high q) _ _ l,q.H _ l,high q _ l]
  L k := (valid q k).1

theorem limitTap (k : Nat) : (limit q).tap k=q.tap k :=
  Rightmost.unique ((limit q).change k) (valid q k)

theorem every (k : Nat) : Tuned (limit q) k := by
  have g (i : Int) (h : q.tap (k+1)≤i) :=
    stable q (k+1) i (Int.lt_of_lt_of_le (q.decrease (k+1)) h)
  rw [Tuned,limitTap]
  change frame (field q) (q.P*anchor k) (q.tap (k+1))=_
  rw [Ruler.same g _ _ (by omega),←q.add,first]

theorem beyond (n t : Nat) (i : Int) (l : q.tap (n+1)<i) :
    frame (limit q).x t i=frame (finite q n).x t i :=
  Ruler.same (a:=i) (fun j h => stable q n j (by omega)) _ _ (Int.le_refl _)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
