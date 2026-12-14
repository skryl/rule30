import Rule30.Quad.GliderFringe

/-!
Combine small light cones with selected runs of six-ray fringe
checks. Each segment starts from a known prefix and an unrestricted
continuation. Its final mask may safely be discarded.
-/
namespace Rule30.Quad.Glider.Fringe
open Packet Plan.Packed Ruler

inductive Segment where
  | hop (ticks keep : Nat)
  | wave (ticks width schedule : Nat)

def length : Segment → Nat
  | .hop t _ => t
  | .wave t _ _ => t

def span : List Segment → Nat
  | [] => 0
  | f::r => length f+span r

def width (n : Nat) : Segment → Nat
  | .hop t k => n-2*t+k
  | .wave _ m _ => m

def value (n a : Nat) : Segment → Nat
  | .hop t _ => evolve (a &&& ones n) t
  | .wave t _ _ => evolve a t

def good (n a p : Nat) : Segment → Bool
  | .hop t k => safe n a t k && steady a p t
  | .wave t m w => walk m (evolve a t) p n a (ones 64) w t

def verify (m b : Nat) (p n a : Nat) : List Segment → Bool
  | [] => decide (m≤n) && agree m a b
  | f::r => good n a p f && verify m b (p+length f) (width n f) (value n a f) r

variable {x : Row} {j : Int} {m b p n a : Nat}

theorem passed {f : Segment} (h : Has x j n a) (ok : good n a p f=true) :
    Quiet x j p (length f) ∧ Has (frame x (length f)) j (width n f) (value n a f) := by
  cases f with
  | hop t k =>
    rw [good,Bool.and_eq_true] at ok
    have c := ok.1
    rw [safe,Bool.and_eq_true,decide_eq_true_eq] at c
    exact ⟨quiet h c.1 ok.2,extend h ok.1⟩
  | wave t m w => exact walked (begin h) ok

theorem verified {l : List Segment} (h : Has x j n a) (ok : verify m b p n a l=true) :
    Quiet x j p (span l) ∧ Has (frame x (span l)) j m b := by
  induction l generalizing p n a x with
  | nil =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [span,origin]
    exact ⟨fun _ lt => by omega,h.replace ok.1 ok.2⟩
  | cons f l ih =>
    rw [verify,Bool.and_eq_true] at ok
    obtain ⟨o,u⟩ := passed h ok.1
    obtain ⟨w,v⟩ := ih u ok.2
    rw [span,add]
    exact ⟨o.append w,v⟩

end Rule30.Quad.Glider.Fringe
