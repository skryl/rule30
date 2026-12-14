import Rule30.WatchHeadWalkSwap
import Rule30.WatchHeadBalancesDecode

/-!
At each handoff the leftmost one and the last disagreement with a
ten-site shift determine the rank. This gives the whole pair and
every record from a single row. Only a bound on the visible region
is needed, and this bound grows by one site per tick.
-/
namespace Rule30.HeadWalk
open HeadBalances (seek)

def differs (x : Row) : Row := fun j => x j ^^ x (j+10)

def rank (x : Row) (r : Nat) :=
  (seek (differs x) (-1) r (2*r)-10-seek x 1 (-r) (2*r)).toNat/48-1

def read (x : Row) (r : Nat) :=
  (amount mode (rank x r) false,amount mode (rank x r) true)

def fits (t n r : Nat) := t+10≤r ∧ 48*(n+1)≤t+r

variable {x : Row} {t n r : Nat}

private theorem up {j : Int} (e : Center.Edge x j) (i : Int) (l : i≤j) (h : j≤i+r) :
    seek x 1 i r=j := by
  induction r generalizing i with
  | zero => rw [seek];omega
  | succ r ih =>
    rw [seek]
    by_cases a : i=j
    · rw [a,e.1,if_pos rfl]
    rw [e.2 _ (by omega),if_neg (by decide)]
    exact ih _ (by omega) (by omega)

private theorem down {j : Int} (e : x j=true ∧ ∀ k>j,x k=false) (i : Int)
    (l : j≤i) (h : i≤j+r) : seek x (-1) i r=j := by
  induction r generalizing i with
  | zero => rw [seek];omega
  | succ r ih =>
    rw [seek]
    by_cases a : i=j
    · rw [a,e.1,if_pos rfl]
    rw [e.2 _ (by omega),if_neg (by decide)]
    exact ih _ (by omega) (by omega)

theorem Machine.mark (e : Machine x t n) :
    differs x (10+↑t)=true ∧ ∀ i>10+(t:Int),differs x i=false := by
  constructor
  · rw [differs,show 10+(t:Int)+10=20+↑t by omega,e.high _ (by decide),e.high _ (by decide)]
    decide +kernel
  intro i h
  rw [differs,show i+10=i-↑t+10+↑t by omega,←Int.sub_add_cancel i (t:Int)]
  rw [e.high _ (by omega),show i-↑t+↑t-↑t=i-(t:Int) by omega,
    e.high _ (by omega),HeadWalk.high _ (by omega),HeadWalk.high _ (by omega),periodic]
  simp

theorem Machine.decode (e : Machine x t n) (a : fits t n r) : rank x r=n := by
  unfold fits at a
  rw [rank,down e.mark _ (by omega) (by omega),up e.low _ (by omega) (by omega)]
  omega

theorem Machine.parsed (e : Machine x t n) (a : fits t n r) (l : Nat) :
    read (run x (24*l)) (r+24*l)=(amount mode (n+l) false,amount mode (n+l) true) := by
  rw [read,(e.forever l).decode (by unfold fits at *;omega)]

theorem installed (x y h : Nat) :
    let n := start x y h
    read (source n) (48*(n+1))=(x,y) := by
  dsimp only
  rw [read,(initially _).decode (by unfold fits;omega),(pair mode _ _ _).2.1,(pair mode _ _ _).2.2]

theorem Machine.visits (e : Machine x t n) (a b d : Nat) :
    ∃ l v,d<l ∧ Machine (run x (24*l)) (t+24*l) v ∧
      amount mode v false=a ∧ amount mode v true=b := by
  obtain ⟨p,s,q⟩ := pair mode a b (n+d)
  let v := start a b (n+d)
  have g : n+d<v := p
  have u := e.forever (v-n)
  rw [show n+(v-n)=v by omega] at u
  exact ⟨v-n,v,by omega,u,s,q⟩

end Rule30.HeadWalk
