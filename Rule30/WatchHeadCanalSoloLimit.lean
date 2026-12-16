import Rule30.WatchHeadCanalSolo

/-! Every finite width needs one finite translation. The simultaneous
limit exists at every site. Its western exterior has no periodicity
guarantee. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
open Fast (Clock)
open Ruler (frame)
variable (q : Clock)

def field (i : Int) := q.row (offset q (q.d-i).toNat) i

theorem stable (n : Nat) (i : Int) (l : q.tap (3*n+1)<i) :
    field q i=q.row (offset q n) i := by
  rw [field]
  by_cases h : n≤(q.d-i).toNat
  · exact settled q h i l
  have b := Unison.depth q (3*(q.d-i).toNat+1)
  exact (settled q (show (q.d-i).toNat≤n by omega) i (by omega)).symm

theorem high (i : Int) (l : q.d≤i) : field q i=q.x i :=
  q.fixed _ _ l

theorem valid (k : Nat) :
    Rightmost (frame (field q) (q.P*2^k)) (field q) (q.tap k) := by
  have h (i : Int) (l : q.tap k≤i) := stable q k i
    (Int.lt_of_lt_of_le (q.decreasing (by omega : k<3*k+1)) l)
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

theorem every (k : Nat) : Ready (limit q) k := by
  have g (i : Int) (h : q.tap (3*k+2)≤i) :=
    stable q (k+1) i (Int.lt_of_lt_of_le
      (q.decreasing (by omega : 3*k+2<3*(k+1)+1)) h)
  have p (s : Nat) : bit (limit q) k s=bit q k (offset q (k+1)+s) := by
    rw [bit,bit,pin,pin,limitTap]
    change frame (field q) (q.P*(s+2^(3*k))) (q.tap (3*k+2))=_
    rw [Ruler.same g _ _ (Int.le_refl _),←q.add,Nat.add_assoc]
  rw [Ready,clear,p,p,Nat.add_zero,Nat.zero_add]
  exact align_clear q k (offset q k)

theorem loaded {p : CTS.Program} (h : q.Loaded p) : (limit q).Loaded p := by
  apply Eq.trans _ h
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  exact Ruler.same (high q) _ (q.d+1+↑i.val) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
