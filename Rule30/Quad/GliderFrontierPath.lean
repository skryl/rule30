import Rule30.Quad.GliderFrontierStep

/-! Mix ordinary packed-cone checks and correlated frontier walks. -/
namespace Rule30.Quad.Glider.Frontier
open Ruler Packet Plan.Packed
open Quick.Seven.Library.Steer (Cone.test)
open Center.Masks (full)

inductive Segment where
  | cone (ticks keep : Nat)
  | wave (ticks width support : Nat)

def duration : Segment → Nat
  | .cone t _ => t
  | .wave t _ _ => t

def span : List Segment → Nat
  | [] => 0
  | g::r => duration g+span r

def width (n : Nat) : Segment → Nat
  | .cone t k => n-2*t+k
  | .wave _ m _ => m

def good (d p n a : Nat) : Segment → Bool
  | .cone t k =>
    decide (2*t≤n) && Cone.test (2*t) (a >>> (n-2*t)) t k && steady a p t
  | .wave t m w => walk m (evolve a t) d p n a (full d) w t

def verify (m b d : Nat) (p n a : Nat) : List Segment → Bool
  | [] => decide (m≤n) && agree m a b
  | g::r => good d p n a g && verify m b d (p+duration g) (width n g) (evolve a (duration g)) r

variable {x : Row} {j : Int} {d p n a m b : Nat}

theorem passes {g : Segment} (h : Has x j n a) (ok : good d p n a g=true) :
    Quiet x j p (duration g) ∧ Has (frame x (duration g)) j (width n g) (evolve a (duration g)) := by
  cases g with
  | cone t k =>
    rw [good,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨quiet h ok.1.1 ok.2,Lanes.retain h ok.1.1 ok.1.2⟩
  | wave t m w => exact walked (begin d h) ok

theorem verified {l : List Segment} (h : Has x j n a) (ok : verify m b d p n a l=true) :
    Quiet x j p (span l) ∧ Has (frame x (span l)) j m b := by
  induction l generalizing p n a x with
  | nil =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [span,origin]
    exact ⟨fun _ lt => by omega,h.replace ok.1 ok.2⟩
  | cons g r ih =>
    rw [verify,Bool.and_eq_true] at ok
    obtain ⟨u,v⟩ := passes h ok.1
    obtain ⟨a,b⟩ := ih v ok.2
    rw [span,add]
    exact ⟨u.append a,b⟩

end Rule30.Quad.Glider.Frontier
