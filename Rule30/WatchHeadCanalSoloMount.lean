import Rule30.WatchHeadCanalSoloBlind

/-! Move the selected raw contact to the port, preserving every
moving site at or east of it on every tick. When the header period
is 256 the periodic western plate supplies all clock witnesses. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
namespace Mount
open Fast (Clock)
open Gate (entry port stage)

variable (q : Clock) (k t n : Nat)

def source : Row := fun i => q.x (i-entry t n+pin q k)
def board := Gate.stage t n (source q k t n)

theorem translated (r : Nat) (i : Int) :
    run (source q k t n) r i=run q.x r (i-entry t n+pin q k) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem same (r : Nat) (i : Int) (l : entry t n≤i) :
    Ruler.frame (board q k t n) r i=Ruler.frame q.x r (i-entry t n+pin q k) := by
  rw [board,Ruler.frame,Ruler.frame,Gate.rays _ _ _ _ _ (by omega),translated]
  congr 1
  omega

theorem read : Gate.heard (board q k t n) ↔ run q.x t (pin q k+↑t)=false := by
  rw [board,Gate.alarm,translated,entry]
  rw [show port t n-(port t n-↑t)+pin q k=pin q k+↑t by omega]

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

theorem place : pin q k≤q.d := by unfold pin Clock.tap;omega

variable (period : q.P=256)

def clock (period : q.P=256) : Clock where
  x := board q k t n
  d := entry t n+(q.d-pin q k)
  P := q.P
  E := q.E
  H := by
    intro i hi
    have l := place q k
    rw [same _ _ _ _ _ _ (by omega),q.H _ (by omega),board,
      Gate.upper _ _ _ _ (by omega),source]
  B j := (entry t n+(q.d-pin q k)-Flare.Retry.Anchor.inspect (2^(8+j))).toNat
  L j := by
    have s := Flare.Retry.Anchor.deep (2^(8+j))
    have h := place q k
    have d := (Gate.length t n).2.1
    unfold Gate.bound at d
    have b : 0≤(↑(2^(8+j):Nat):Int) := Int.ofNat_nonneg _
    rw [period,show 256*2^j=2^(8+j) by rw [Nat.pow_add],
      show entry t n+(q.d-pin q k)-↑(entry t n+(q.d-pin q k)-
        Flare.Retry.Anchor.inspect (2^(8+j))).toNat=
        Flare.Retry.Anchor.inspect (2^(8+j)) by unfold entry;omega]
    exact prepare q k t n _

theorem loaded {p : CTS.Program} (h : q.Loaded p) : (clock q k t n period).Loaded p := by
  apply Eq.trans _ h
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  have l := place q k
  change Ruler.frame (board q k t n) (q.P-1) (entry t n+(q.d-pin q k)+1+↑i.val)=_
  rw [same _ _ _ _ _ _ (by omega)]
  congr 1
  omega

theorem address : pin (clock q k t n period) k=entry t n := by
  apply Rightmost.unique ((clock q k t n period).change (3*k+2))
  have a := q.change (3*k+2)
  change Rightmost (Ruler.frame (board q k t n) (q.P*2^(3*k+2))) (board q k t n) _
  constructor
  · rw [same _ _ _ _ _ _ (by omega),board,Gate.upper _ _ _ _ (by omega),source,
      Int.sub_self,Int.zero_add]
    exact a.1
  intro i hi
  rw [same _ _ _ _ _ _ (by omega),board,Gate.upper _ _ _ _ (by omega),source]
  exact a.2 _ (by unfold pin;omega)

end Mount
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
