import Rule30.WatchRelayCode

/-!
Causal check. In a scheduled true command, change just the old
accumulator cell from one to zero. The alternative marker is a
third speed class. It empties the count and the same receiver
reads it as one. No command or other input is changed.
-/
namespace Rule30.Watched.Control.Fifteen.Relay.Flip

open Store FeedRail
open Twelve.Quarter (Prefix)

def alternate (w : Nat) := unit true w ^^^ 2^6
def early (n w : Nat) := arrival (n+5) (alternate w)
def result (n w : Nat) := output (early n w)
def Marker (x : Nat) := x%2^20=0xe1bcc

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 9000 in
private theorem tables :
    Short.check 8 20 (· == 0xe1bcc) (bits (4*3)) ⟨58,[pack 3 3328]⟩=true ∧
    Short.check 4 20 (· == 0xe1bcc) (bits (4*1)) ⟨35,[block 0xe1bcc]⟩=true ∧
    Short.check 3 13 (fun x => Replay.fits x true) (plan receive) ⟨20,[0xe1bcc]⟩=true := by
  decide +kernel

variable {w x : Nat}

theorem first (h : Held w true) : Marker (arrival 3 (alternate w)) := by
  have a : alternate w%2^13=3328 := (changed (unit_prefix h true) 6).trans rfl
  have b : pack 3 (alternate w)%2^58=pack 3 3328 :=
    Cover.match_start true (Cover.match_start true (Cover.match_start true a))
  exact beq_iff_eq.mp (Short.sound (p:=⟨58,[pack 3 3328]⟩)
    (x:=pack 3 (alternate w)) _ (List.mem_singleton.mpr b) tables.1).2

theorem keep (h : Marker x) (n : Nat) : Marker (arrival n x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [transfer]
    exact beq_iff_eq.mp (Short.load ih tables.2.1).2

theorem marker (h : Held w true) (n : Nat) : Marker (early n w) := by
  rw [early,show n+5=3+(n+2) by omega,transfer]
  exact keep (first h) _

theorem unpack (h : Marker x) :
    Twelve.allowed (plan receive) x=true ∧
    (feed (plan receive) x).testBit 0=false ∧ Held (output x) true := by
  have z := Short.sound (x:=x) (p:=⟨20,[0xe1bcc]⟩) _ (List.mem_singleton.mpr h) tables.2.2
  exact ⟨z.1,Replay.sound (initial _ _) z.2⟩

def stage (n : Nat) : Stage := ⟨n,true⟩
def original (n w : Nat) (p : Rail) := (stage n).launch p w
def modified (n w : Nat) (p : Rail) :=
  Watched.flip (original n w p) (↑(stage n).width+2)

theorem altered (n w : Nat) (p : Rail) :
    modified n w p=build (FeedRail.rewind (stage n).trace p) (pack (n+5) (alternate w)) := by
  rw [modified,original,Stage.point,show ↑(stage n).width+2=site (n+5) 6 by
    unfold stage Stage.width Stage.depth site;dsimp;omega]
  exact toggle _ _ _ _

theorem middle (n w : Nat) (p : Rail) :
    Gap (modified n w p) (stage n).cut
      (build (FeedRail.rewind (plan receive) p) (early n w)) := by
  rw [altered,Stage.trace,chain]
  have a := journey (bits:=bits (4*(n+5))) (pass (alternate w) (n+5)).1
    (FeedRail.rewind (plan receive) p)
  rw [size,show 9*(4*(n+5))=36*(n+5) by omega] at a
  exact a

theorem finish (h : Held w true) (n : Nat) (p : Rail) :
    Held (result n w) true ∧
    Gap (modified n w p) (stage n).duration (build p (result n w <<< 1)) := by
  obtain ⟨a,b,c⟩ := unpack (marker h n)
  have g := journey a p
  rw [receive_time,←low b] at g
  exact ⟨c,(middle n w p).trans g⟩

theorem count (h : Held w true) (n : Nat) (p : Rail) :
    let s := stage n
    let z := original n w p
    let y := modified n w p
    (∃ x, ∀ i : Nat, run z s.cut (1+↑i)=(pack 2 x).testBit i) ∧
    Depth (run y s.cut) 0 ∧
    run z s.duration 2=false ∧ run y s.duration 2=true := by
  obtain ⟨x,t⟩ := received h true n
  obtain ⟨u,g⟩ := finish h n p
  have b := (stage n).fields p h
  dsimp only
  refine ⟨?_,?_,b.2.2.2.2.2,?_⟩
  · rw [original,((stage n).split p w).eq]
    refine ⟨x,?_⟩
    rw [show (stage n).middle w=pack 2 x from t]
    exact Control.right _ _
  · rw [(middle n w p).eq]
    refine ⟨_,?_,Control.right _ _⟩
    have m := marker h n
    unfold Marker at m
    change early n w%32768≠16332
    omega
  rw [g.eq]
  change (result n w <<< 1).testBit 1=true
  simpa [Nat.testBit_shiftLeft] using u.value

end Rule30.Watched.Control.Fifteen.Relay.Flip
