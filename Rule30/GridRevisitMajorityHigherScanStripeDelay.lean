import Rule30.GridRevisitMajorityHigherScanStripeBoard

/-! The obstruction persists for short eastward delays. An alternating
interval at a later tick would force an alternating interval at the
emission tick, even when both exterior continuations are arbitrary. -/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 4200000
set_option Elab.async false
attribute [local irreducible] Rule30.run

namespace Higher.Lever.Sweep.Patch

variable {x : Row} {p z : Int}

theorem recover (h : ∀i : Int,p+1≤i → i≤p+4 → Rule30.step x i=decide ((i-z)%2=0)) :
    x p=decide ((p-z)%2=0) := by
  have f : ∀a b c d e g q : Bool,
      localRule a b c=(!q) → localRule b c d=q →
      localRule c d e=(!q) → localRule d e g=q → a=q := by decide +kernel
  have h1 := h (p+1) (by omega) (by omega)
  have h2 := h (p+2) (by omega) (by omega)
  have h3 := h (p+3) (by omega) (by omega)
  have h4 := h (p+4) (by omega) (by omega)
  have u : decide ((p+1-z)%2=0)=(!decide ((p-z)%2=0)) := by
    by_cases a : (p-z)%2=0
    · rw [decide_eq_true a,decide_eq_false (by omega)]; rfl
    rw [decide_eq_false a,decide_eq_true (by omega)]; rfl
  rw [Rule30.step,show p+1-1=p by omega,show p+1+1=p+2 by omega,u] at h1
  rw [Rule30.step,show p+2-1=p+1 by omega,show p+2+1=p+3 by omega,
    show (p+2-z)%2=(p-z)%2 by omega] at h2
  rw [Rule30.step,show p+3-1=p+2 by omega,show p+3+1=p+4 by omega,
    show (p+3-z)%2=(p+1-z)%2 by omega,u] at h3
  rw [Rule30.step,show p+4-1=p+3 by omega,show (p+4-z)%2=(p-z)%2 by omega] at h4
  exact f _ _ _ _ _ _ _ h1 h2 h3 h4

theorem rewind (t : Nat)
    (h : ∀i : Int,p+↑t≤i → i≤p+4*↑t → run x t i=decide ((i-z)%2=0)) :
    x p=decide ((p-z)%2=0) := by
  induction t with
  | zero =>
    rw [Rule30.run] at h
    exact h p (by omega) (by omega)
  | succ t ih =>
    apply ih
    intro i a b
    apply recover
    intro j u v
    rw [←Rule30.run]
    exact h j (by omega) (by omega)

theorem Blocked.delay (h : Blocked x p) (t : Nat) (j : Int)
    (l : j≤p+↑t+1) (u : p+4+4*↑t≤z) :
    ¬∀i : Int,j<i → i≤z → run x t i=decide ((i-z)%2=0) := by
  intro g
  apply h.excludes z
  intro i a b
  apply rewind t
  exact fun r c d => g r (by omega) (by omega)

theorem noDelayedStrip {k m l : Nat} {w : List Nat} {a : Tape}
    (b : a 0=false) (h : value w a=power k (2*m+1)) (e : index k<l)
    (u : 6≤index k) (t : Nat) (v : t≤13) (z : Int) :
    let y := run (board w l a) (arrival w a+(index k/2+2)+t)
    let p := place w a-↑(index k/2+2:Nat)+↑t
    ∀j : Int,p≤j → j≤p+1 → j+45≤z → ¬∀i : Int,j<i → i≤z → y i=decide ((i-z)%2=0) := by
  dsimp only
  intro j f g d
  rw [run_add _ _ t]
  exact (obstruction b h e u).2.delay t j g (by omega)

end Higher.Lever.Sweep.Patch
end Rule30.Grid.Revisit.Majority
