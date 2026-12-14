import Rule30.WatchHeadMuxCausal
import Rule30.Cascade

/-!
For every length r the first r records return for a complete new pass
while the original advancing scan is writing fresh records. Repetitions
grow without a bound on a single fixed input. A substituted triple in
the returning pass has the same downstream effect as in the first pass.
The two passes use disjoint sites throughout that comparison.
-/
namespace Rule30.HeadMux
open PhaseReader PhaseReader.Memory.Route

def span (r : Nat) := 2 + 24*r
def jump (r : Nat) := 2^span r
def delay (r : Nat) := 16*jump r

theorem far (r : Nat) : r < jump r := by
  have t : span r < 2^span r := Nat.lt_two_pow_self
  unfold span at t
  unfold jump span
  omega

theorem longer (r : Nat) : delay r < delay (r+1) := by
  have u : jump r < jump (r+1) := by
    have h := Nat.pow_le_pow_right (by decide : 0<2)
      (show span r + 1 ≤ span (r+1) by unfold span;omega)
    rw [Nat.pow_succ] at h
    have a : 0 < 2^span r := Nat.pow_pos (by decide)
    unfold jump
    omega
  unfold delay
  omega

/-- Every ray at and above the last requested record returns, even
the intermediate rows between the observations. -/
theorem returns (p : Bool) (ds : List Card) (r m t : Nat) (j : Int) (hj : -24*r ≤ j) :
    front (seed p ds) (t+jump r*m) j = front (seed p ds) t j := by
  have once (s : Nat) :
      front (seed p ds) (s+jump r) j = front (seed p ds) s j := by
    have e (u : Nat) :
        Cascade.frame (seed p ds) 1 u (1-j) = front (seed p ds) u j := by
      rw [Cascade.frame,front]
      congr 1
      omega
    rw [←e,←e]
    exact Cascade.prefix_period _ _ (tails p ds).2 (span r) s (1-j) (by unfold span;omega)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,once,ih]

def replay (p : Bool) (ds : List Card) (r : Nat) := front (seed p ds) (delay r)

theorem repeat_view (p : Bool) (ds : List Card) (n r t : Nat)
    (j : Int) (bound : 24*(n+1) - 24*r ≤ j) :
    view (board (replay p ds r) n) t j = view (board (seed p ds) n) t j := by
  rw [view,view,board,board,replay,Connect.local_eq,Connect.local_eq,
    ←combine,←combine,←combine,atSite,atSite,atSite,atSite]
  rw [show delay r + (16*n + t) = 16*n+t+jump r*16 by unfold delay;omega]
  exact returns p ds _ _ _ _ (by omega)

private theorem point (x : Row) (n : Nat) :
    packet (front x (delay n)) = fun k => atSite
      (run x (delay n + (16*k+12))) (delay n + origin k) := by
  funext k i
  rw [packet_at,atSite,atSite]
  have e : front x (delay n) = atSite (run x (delay n)) (delay n) := by
    funext j
    rw [front,atSite,Int.add_comm]
  rw [e,shift,←run_add]
  congr 1
  omega

theorem repeat_packet (p : Bool) (ds : List Card) {n r : Nat} (h : n < r) :
    Stored (packet (replay p ds r) n)
      (writeA (card ds n).a (address p ds n))
      (writeB (card ds n).b (address p ds n)) (address p ds n) := by
  intro i hi
  unfold packet
  rw [repeat_view _ _ _ _ _ _ (by omega)]
  exact (visit p ds n).stored i hi

/-- Two simultaneous selectors. The older one is on the right. -/
theorem parallel (p : Bool) (ds : List Card) {n r : Nat} (h : n<r) :
    let x := run (seed p ds) (delay r + (16*n+12))
    let k := jump r+n
    let showAt := fun j d q => Stored (atSite x j)
      (writeA (Card.a d) q) (writeB (Card.b d) q) q
    showAt (delay r + origin n) (card ds n) (address p ds n) ∧
    showAt (origin k) (card ds k) (address p ds k) ∧
    (delay r + origin n) - origin k = 24*jump r := by
  have a := repeat_packet p ds h
  rw [replay,point] at a
  have b := (visit p ds (jump r+n)).stored
  rw [packet_at,show 16*(jump r+n)+12=delay r+(16*n+12) by unfold delay;omega] at b
  exact ⟨a,b,by unfold origin delay;omega⟩

/-- Arbitrary replacement of the old A, B and address on a returning
pass works through the last requested record. -/
theorem replay_edit (p : Bool) (ds : List Card) {n k r : Nat} (h : n+1+k < r)
    (a b q : Bool) :
    let u := address (choose a b q) (ds.drop (n+1)) k
    let d := card (ds.drop (n+1)) k
    Stored (packet (resume (packet (replay p ds r) n) a b q) k)
      (writeA d.a u) (writeB d.b u) u := by
  have s := ((visit p ds n).resume a b q k).stored
  dsimp only
  intro i hi
  refine (s i hi).trans ?_
  simp only [packet,physical]
  apply light_cone
  intro j lo _
  rw [resume,resume,front,front]
  apply light_cone
  intro v hv _
  rw [put,put]
  have same : packet (replay p ds r) n v = packet (seed p ds) n v :=
    repeat_view _ _ _ _ _ _ (by omega)
  simp only [packet] at same
  rw [same]

/-- The concurrent fresh pass has even the same raw packet after
an old edit. The separation suffices for the comparison horizon. -/
theorem fresh (p : Bool) (ds : List Card) {n k r : Nat} (h : n+1+k < r)
    (a b q : Bool) :
    let x := run (seed p ds) (delay r+(16*n+12))
    let y := install x (delay r + origin n) a b q
    let j := jump r + (n+1+k)
    Stored (atSite (run y (16*(k+1))) (origin j))
      (writeA (card ds j).a (address p ds j))
      (writeB (card ds j).b (address p ds j)) (address p ds j) := by
  dsimp only
  intro i hi
  have e := (visit p ds (jump r + (n+1+k))).stored i hi
  rw [packet_at,atSite,show 16*(jump r+(n+1+k))+12 =
    delay r+(16*n+12)+16*(k+1) by unfold delay;omega,run_add] at e
  refine e.trans ?_
  rw [atSite]
  apply light_cone
  intro j _ hj
  have f := far r
  have lo : j < delay r + origin n := by
    change i<8 at hi
    unfold origin delay at *
    omega
  rw [install,atSite,outside _ _ _ _ _ (by omega),atSite]
  congr 1
  omega

end Rule30.HeadMux
