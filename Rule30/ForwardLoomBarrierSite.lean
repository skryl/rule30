import Rule30.ForwardLoomBarrierRank

/-! The physical head tap at the first marked launch is on
the unconstrained side of the boundary. -/
namespace Rule30.SparseTag.Posting
open ForwardLoom
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)
open Offset (raw)

variable (d m n : Nat) (b : Bool) {i : Nat}

def fence := (station d m n).point+591
def markSite (k : Nat) :=
  (clock d m n b).tap (3*k+1)+↑(Record.stamp (raw (d+1) m n b) k)

theorem reserved (h : Mark (state program (raw (d+1) m n b) i))
    (a : Couple.Path target (raw (d+1) m n b) i) :
    Record.stamp (raw (d+1) m n b) i≤(station d m n).reserve := by
  let w := raw (d+1) m n b
  obtain ⟨j,l,e⟩ := (due w).mp ⟨i,h⟩
  have u : i≤j := Nat.le_of_not_lt (fun r => (a j r).2 e)
  change Record.stamp w i≤Duel.budget (Offset.size (d+1) (m+n))
  rw [←Offset.length (d+1) m n b]
  exact Couple.bounded target w i (deadline w.length+3) (by omega)

private theorem behind (x y : Int) (t u p : Nat) (a : t+2*p+3738≤u)
    (r : x≤y+↑t+2*↑p+3147) : x+591≤y+↑u := by omega

theorem exterior (h : Mark (state program (raw (d+1) m n b) i))
    (a : Couple.Path target (raw (d+1) m n b) i) :
    let c := clock d m n b
    let w := raw (d+1) m n b
    let k := lastAddress i (state program w i).tape
    fence d m n≤c.tap k+↑(Record.stamp w i) := by
  let k := lastAddress i (state program (raw (d+1) m n b) i).tape
  let c := clock d m n b
  have q := ahead d m n b h a.live
  have l := reserved d m n b h a
  have g : c.P*2^k≤(station d m n).reserve := by
    dsimp only at q
    change (station d m n).ticks+2*(c.P*2^k)+3738≤_ at q
    omega
  have t := Barrier.location (s:=station d m n) (c:=c)
    ((station d m n).installed (entry d m n b))
    (Focus.power (Rotor.Front.Pair.Compass.Queue.Fast.raw program)) g
  exact behind _ _ _ _ _ q t

theorem outside (h : Mark (state program (raw (d+1) m n b) i))
    (a : Couple.Path target (raw (d+1) m n b) i) {q : Nat}
    (e : q≤lastAddress i (state program (raw (d+1) m n b) i).tape) :
    fence d m n≤(clock d m n b).tap q+↑(Record.stamp (raw (d+1) m n b) i) := by
  have g := exterior d m n b h a
  dsimp only at g
  rcases Nat.lt_or_eq_of_le e with t|rfl
  · have := (clock d m n b).decreasing t
    omega
  exact g

theorem across (h : Mark (state program (raw (d+1) m n b) i))
    (a : Couple.Path target (raw (d+1) m n b) i) :
    fence d m n≤markSite d m n b i :=
  outside d m n b h a (q:=3*i+1) (by unfold lastAddress;omega)

end Rule30.SparseTag.Posting
