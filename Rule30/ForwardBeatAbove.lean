import Rule30.ForwardBeatPair

/-!
A complete pair, not just the selected side, lies strictly above
the marker during every write. In particular both sampled bits
are unchanged by the half interval, however many ticks elapsed
between the read and the first sample.
-/
namespace Rule30.ForwardBeat
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (budget panel data)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk coast level depth scale)
open ForwardPulse (rail)
open ForwardEdge (At)
open ForwardRhythm (Hit Ready)
open ForwardDelay (view)
open ForwardLocal (rate)

def Above (p : Program) (n : Nat) (w : Word) (x : Desk) :=
  (panel p).tap (level n w+2)<rail (-2) x.lag-1

variable {p : Program} {n T O d t : Nat} {w : Word} {x : Desk} {b : Bool} {e : Hit}

theorem above (g : At p O e.port (depth n (b::w)) T) :
    Above p (n+1) w (e.out d) := by
  have l : depth n (b::w)≤level (n+1) w := by
    unfold depth level Queue.limit
    split <;> omega
  have a := (panel p).decreasing (show depth n (b::w)<level (n+1) w+1 by omega)
  have c := (panel p).decreasing (show level (n+1) w+1<level (n+1) w+2 by omega)
  have m := g.position
  rw [ForwardEdge.ray,ForwardLocal.offset] at m
  change (panel p).tap (level (n+1) w+2)<rail (-2) e.port.pose.lag-1
  split at m <;> omega

theorem Above.put (h : Above p n w x) (v : Bool) :
    Above p n (w++[v]) (coast d x t) := by
  unfold Above
  rw [ForwardBounce.level_put]
  exact Int.lt_trans ((panel p).decreasing (show level n w+2<level n w+3+2 by omega)) h

theorem Above.same (h : Above p n w x) (f : Ready p O x) (u : Nat) :
    raw x (u+4*budget (data p).length (scale n w))=raw x u := by
  let q := panel p
  let i := level n w+2
  let a := O+x.time
  have l : Rightmost (frame (q.stream a) (budget (data p).length (2^i))) (q.stream a)
      (q.tap i) := by
    have c := q.stride a i 1
    have b := q.periodic a i 1
    rw [Nat.mul_one] at c b
    change Rightmost (q.after (q.stream a) (2^i)) _ _
    rw [q.clock]
    exact ⟨by rw [c];simp,b⟩
  have g := ForwardDelay.shifted l (x.lag+u)
  have e : 2^i=4*scale n w := by unfold i scale;rw [Nat.pow_add];omega
  rw [e,rate] at g
  obtain ⟨_,_,_,k⟩ := f
  rw [raw,raw,k,ForwardDelay.along,ForwardDelay.along,←Nat.add_assoc]
  unfold view
  change q.tap i<rail (-2) x.lag-1 at h
  exact Prod.ext (g.2 _ (by omega)) (g.2 _ (by omega))

end Rule30.ForwardBeat
