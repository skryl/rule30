import Rule30.WatchHeadCanalSoloResult

/-! Place any power-of-two Fast clock. The western plate supplies
fresh witnesses irrespective of the supplied table size. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
open Fast (Clock)
open Solo Solo.Gate

private theorem edge (q : Clock) (k : Nat) : Clock.tap q k≤q.d := by unfold Clock.tap;omega

variable (q : Clock) (k t n : Nat)
def source : Row := fun i => q.x (i-entry t n+q.tap k)
def board := Gate.stage t n (source q k t n)

theorem translated (r : Nat) (i : Int) :
    run (source q k t n) r i=run q.x r (i-entry t n+q.tap k) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem same (r : Nat) (i : Int) (l : entry t n≤i) :
    Ruler.frame (board q k t n) r i=Ruler.frame q.x r (i-entry t n+q.tap k) := by
  rw [board,Ruler.frame,Ruler.frame,Gate.rays _ _ _ _ _ (by omega),translated]
  congr 1
  omega

theorem read : Gate.heard (board q k t n) ↔ run q.x t (q.tap k+↑t)=false := by
  rw [board,Gate.alarm,translated,entry]
  rw [show port t n-(port t n-↑t)+q.tap k=q.tap k+↑t by omega]

theorem prepare (j : Nat) :
    Ruler.frame (board q k t n) (2^j) (Flare.Retry.Anchor.inspect (2^j))≠
      board q k t n (Flare.Retry.Anchor.inspect (2^j)) := by
  have h := Flare.Retry.Anchor.changed (Flare.Retry.Anchor.prepared 0) j
  have e := Flare.Retry.Anchor.deep (2^j)
  have u : 0≤(↑(2^j:Nat):Int) := Int.ofNat_nonneg _
  have d := (Gate.length t n).2.1
  have lo (i : Int) (l : i<0) : board q k t n i=Flare.Retry.Anchor.put 0 i := by
    rw [board,Gate.lower _ _ _ _ (by omega),(Flare.Retry.Anchor.prepared 0).below _ l]
  have f : Ruler.frame (board q k t n) (2^j) (Flare.Retry.Anchor.inspect (2^j))=
      Ruler.frame (Flare.Retry.Anchor.put 0) (2^j) (Flare.Retry.Anchor.inspect (2^j)) :=
    light_cone (fun i _ _ => lo i (by omega))
  rw [f,lo _ (by omega)]
  exact h

variable (order : Nat) (period : q.P=2^order)

def clock (period : q.P=2^order) : Clock where
  x := board q k t n
  d := entry t n+(q.d-Clock.tap q k)
  P := q.P
  E := q.E
  H := by
    intro i hi
    have l := edge q k
    rw [same _ _ _ _ _ _ (by omega),q.H _ (by omega),board,
      Gate.upper _ _ _ _ (by omega),source]
  B j := (entry t n+(q.d-Clock.tap q k)-Flare.Retry.Anchor.inspect (2^(order+j))).toNat
  L j := by
    have s := Flare.Retry.Anchor.deep (2^(order+j))
    have h := edge q k
    have d := (Gate.length t n).2.1
    unfold Gate.bound at d
    have b : 0≤(↑(2^(order+j):Nat):Int) := Int.ofNat_nonneg _
    rw [period,show 2^order*2^j=2^(order+j) by rw [Nat.pow_add],
      show entry t n+(q.d-Clock.tap q k)-↑(entry t n+(q.d-Clock.tap q k)-
        Flare.Retry.Anchor.inspect (2^(order+j))).toNat=
        Flare.Retry.Anchor.inspect (2^(order+j)) by unfold entry;omega]
    exact prepare q k t n _

theorem loaded {p : CTS.Program} (h : q.Loaded p) : (Landing.clock q k t n order period).Loaded p := by
  apply Eq.trans _ h
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  have l := edge q k
  change Ruler.frame (board q k t n) (q.P-1) (entry t n+(q.d-Clock.tap q k)+1+↑i.val)=_
  rw [same _ _ _ _ _ _ (by omega)]
  congr 1
  omega

theorem address : Clock.tap (Landing.clock q k t n order period) k=entry t n := by
  apply Rightmost.unique ((Landing.clock q k t n order period).change k)
  have a := q.change k
  change Rightmost (Ruler.frame (board q k t n) (q.P*2^k)) (board q k t n) _
  constructor
  · rw [same _ _ _ _ _ _ (by omega),board,Gate.upper _ _ _ _ (by omega),source,
      Int.sub_self,Int.zero_add]
    exact a.1
  intro i hi
  rw [same _ _ _ _ _ _ (by omega),board,Gate.upper _ _ _ _ (by omega),source]
  exact a.2 _ (by omega)


theorem earlier {i : Nat} (l : i≤k) :
    Clock.tap (Landing.clock q k t n order period) i=entry t n+(Clock.tap q i-Clock.tap q k) := by
  have h : Clock.tap q k≤Clock.tap q i := by
    rcases Nat.eq_or_lt_of_le l with e|e
    · rw [e];exact Int.le_refl _
    exact Int.le_of_lt (q.decreasing (show i<k by omega))
  apply Rightmost.unique ((Landing.clock q k t n order period).change i)
  have a := q.change i
  change Rightmost (Ruler.frame (board q k t n) (q.P*2^i)) (board q k t n) _
  constructor
  · rw [same _ _ _ _ _ _ (by omega),board,Gate.upper _ _ _ _ (by omega),source,
      show entry t n+(Clock.tap q i-Clock.tap q k)-entry t n+Clock.tap q k=Clock.tap q i by omega]
    exact a.1
  intro j hj
  rw [same _ _ _ _ _ _ (by omega),board,Gate.upper _ _ _ _ (by omega),source]
  exact a.2 _ (by change Clock.tap q i<_;omega)

theorem sampled {i : Nat} (l : i≤k) (r : Nat) :
    let c := Landing.clock q k t n order period
    run c.x r (Clock.tap c i+↑r)=run q.x r (Clock.tap q i+↑r) := by
  dsimp only
  have h : Clock.tap q k≤Clock.tap q i := by
    rcases Nat.eq_or_lt_of_le l with e|e
    · rw [e];exact Int.le_refl _
    exact Int.le_of_lt (q.decreasing (show i<k by omega))
  rw [earlier _ _ _ _ _ _ l]
  change Ruler.frame (board q k t n) r _=_
  rw [same _ _ _ _ _ _ (by omega),
    show entry t n+(Clock.tap q i-Clock.tap q k)-entry t n+Clock.tap q k=Clock.tap q i by omega]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
