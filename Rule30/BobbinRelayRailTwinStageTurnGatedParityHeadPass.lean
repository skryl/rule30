import Rule30.BobbinRelayRailTwinStageTurnGatedParityHeadCheck

/-!
Verify a run of negative observations through exact pulses and a partially known marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def audit : List Nat → Bool → Strip → Trace → Bool
  | [],_,_,_ => true
  | q::qs,p,s,[] => blank p s q && audit qs (!p) (Range.advance s) []
  | q::qs,p,s,m::ms => blank p s q &&
      audit qs (!p) (Range.pack (Repeat.nextBits m s.1) 128) ms

def Covered (x : Tape) (n : Nat) (p : Bool) (d : Nat) :=
  ∀t<d, clear (steps x t) n (p ^^ odd t)

variable {x : Tape} {n b : Nat} {p : Bool} {s : Strip} {a : Trace} {qs : List Nat}

theorem stride (h : tail (drop x n) b p) :
    tail (drop (push x) n) (b+2) (!p) := by
  have f := Repeat.before x n 1
  change drop (push x) n=fill (state (push x) n) (drop x n) at f
  rw [f]
  exact follow h _

theorem audited (l : 2≤n) (g : b+2*qs.length≤130) (f : tail (drop x n) b p)
    (e : Range.Inside x (n-2) 128 s)
    (w : a≠[] → Window x n 130 s.1.testBit)
    (r : Future x n a) (o : audit qs p s a=true) :
    Covered x n p qs.length := by
  induction qs generalizing x b p s a with
  | nil => intro t z;simp at z
  | cons q qs ih =>
    rw [List.length_cons] at g
    have pair : blank p s q=true ∧ Covered (push x) n (!p) qs.length := by
      cases a with
      | nil =>
        rw [audit,Bool.and_eq_true] at o
        exact ⟨o.1,ih (by omega) (stride f) e.step (by simp) (a:=[]) rfl o.2⟩
      | cons m ms =>
        rw [audit,Bool.and_eq_true] at o
        rw [future_cons] at r
        have v := Twin.move (l:=128) (w (by simp))
        rw [r.1] at v
        have u : Window (push x) (n-2+2) 130 (Repeat.nextBits m s.1).testBit := by
          rw [Nat.sub_add_cancel l]
          exact v
        exact ⟨o.1,ih (by omega) (stride f) (Range.inside u) (fun _ => v) r.2 o.2⟩
    intro t a
    rw [List.length_cons] at a
    cases t with
    | zero =>
      rw [show (p ^^ odd 0)=p by cases p <;> rfl]
      exact excluded ⟨fun i u => f i (by omega),e,l⟩ pair.1
    | succ t =>
      rw [Nat.add_comm t 1,steps_add,show 1+t=t+1 by omega,flip,
        show (p ^^ (!odd t))=((!p) ^^ odd t) by cases p <;> cases odd _ <;> rfl]
      exact pair.2 _ (by omega)

theorem known {w : Nat} (l : 2≤n) (g : qs.length≤39) (f : tail (drop x n) 51 p)
    (y : ∀i<130,drop x n i=w.testBit i) (r : Future x n a)
    (o : audit qs p (Range.pack w 128) a=true) : Covered x n p qs.length := by
  have v : Window x n 130 w.testBit := y
  have u : Window x (n-2+2) 130 w.testBit := by rwa [Nat.sub_add_cancel l]
  exact audited l (by omega) f (Range.inside u) (fun _ => v) r o

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
