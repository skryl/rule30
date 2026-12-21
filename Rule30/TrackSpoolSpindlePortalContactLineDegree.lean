import Rule30.TrackSpoolSpindlePortalContactLinePins
import Rule30.TransitLagGate

/-!
A raw cell of degree N+1 at explicit linear time. Every variable
is a separate initial site. Taking a difference is a mathematical
test of that single cell, not an operation supplied to the orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact.Line

def trim (n : Nat) (w : Tape) : Tape := fun i=>decide (i<n) && w i
def code (n : Nat) (w : Tape) := host (w n) (trim n w)
def result (n : Nat) (w : Tape) := Rule30.run (code n w) (1992+n) (-3-↑n)

theorem output (n : Nat) (w : Tape) :
    result n w=trail (w n) (trim n w) (padding+n) := by
  rw [result,code,trail,padding,budget.1]
  congr 1 <;> omega

theorem trimmed (n : Nat) (w : Tape) : Zero (trim n w) n ↔ Zero w n := by
  unfold Zero trim
  simp

theorem derivative (n : Nat) (w : Tape) :
    Controlled.Exact.delta n (result n) w=true ↔ Zero w n := by
  have e : trim n (Transit.Integrals.flip w n)=trim n w := by
    funext i
    by_cases h : i=n <;> simp [h,trim,Transit.Integrals.flip]
  rw [Controlled.Exact.delta,output,output,e,show Transit.Integrals.flip w n n=(!w n) by simp [Transit.Integrals.flip],←trimmed n w,
    ←routeAt (trim n w) n]
  exact (show ∀f : Bool → Bool,∀b : Bool,(f b ^^ f (!b))=true ↔ f false≠f true by
    intro f b;cases b <;> simp only [Bool.not_false,Bool.not_true] <;> cases f false <;> cases f true <;> decide)
    (fun a=>trail a (trim n w) (padding+n)) _

theorem descend (n : Nat) (f : Tape → Bool) (p : ∀w,f w=true ↔ Zero w (n+1))
    (w : Tape) : Controlled.Exact.delta n f w=true ↔ Zero w n := by
  have e (x : Tape) : f x=true ↔ Zero x n ∧ x n=false := by
    rw [p]
    constructor
    · intro h;exact ⟨fun i l=>h i (by omega),h n (by omega)⟩
    rintro ⟨u,v⟩ i l
    by_cases z : i=n
    · rw [z,v]
    exact u i (by omega)
  have g : Zero (Transit.Integrals.flip w n) n ↔ Zero w n := by
    constructor <;> intro h i l
    · simpa [Transit.Integrals.flip,show i≠n by omega] using h i l
    simp [Transit.Integrals.flip,show i≠n by omega,h i l]
  have r := e w
  have q := e (Transit.Integrals.flip w n)
  rw [g,show Transit.Integrals.flip w n n=(!w n) by simp [Transit.Integrals.flip]] at q
  rw [Controlled.Exact.delta]
  cases l : f w <;> cases u : f (Transit.Integrals.flip w n) <;> cases b : w n <;> simp_all

theorem degree (n : Nat) (w : Tape) : Transit.Lag.full (n+1) (result n) w=true := by
  rw [Transit.Lag.full]
  suffices ∀j (f : Tape → Bool), (∀x,f x=true ↔ Zero x j) → Transit.Lag.full j f w=true from
    this n _ (derivative n)
  intro j
  induction j with
  | zero => intro f p;exact (p w).2 (fun i h=>by omega)
  | succ j ih => intro f p;rw [Transit.Lag.full];exact ih _ (descend j f p)

theorem anyPair {i j n : Nat} (l : i<j) (u : j≤n) :
    ∃w p q z,Transit.Lag.Polar (result n) w i j p q z :=
  Transit.Lag.gate (degree n (fun _=>false)) l (by omega)

end Contact.Line

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
