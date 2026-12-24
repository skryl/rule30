import Rule30.CouplerStripeRelayLink

/-! One pulse crosses every empty receiver in its way.
All writes are simultaneous statements about the same orbit.
The number of occupied or skipped positions is unrestricted. -/
namespace Rule30.WriteChain.Relay
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near Mark)
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Wave (p : Code) (i k : Nat) : Prop where
  report : Report (row p i) (date k)
  decode : read (row p i) (date k)=p (i+1+k)
  wait : ∀j≤3*k,Held (row p i) (6+2*j) (p i)
  update : Writes (row p i) (date k) (p i) (p (i+1+k))
  cones : ∀j : Nat,k=j+1 → Link p i j

variable {p : Code} {i k : Nat}

theorem wave (h : First (tail p i) k) : Wave p i k :=
  ⟨(reported h).1,(reported h).2,stored h,write h,fun _ e => link (e ▸ h)⟩

theorem Wave.first {p : Code} {i k : Nat} (h : Wave p i k) :
    resultA p i k=((p i).1 ^^ ((p i).2 || (p (i+1+k)).1)) :=
  h.update.first

theorem Wave.second {p : Code} {i k : Nat} (h : Wave p i k) :
    resultB p i k=((p i).2 ^^ ((p (i+1+k)).1 && !(p (i+1+k)).2)) :=
  h.update.second

theorem shifted (h : First (tail p i) k) {j : Nat} (l : j<k) :
    First (tail p (i+j)) (k-j) := by
  refine ⟨by omega,?_,?_⟩
  · intro r u
    have c := h.before (j+r) (by omega)
    unfold tail at c ⊢
    rwa [show i+j+1+r=i+1+(j+r) by omega]
  unfold tail
  rw [show i+j+1+(k-j)=i+1+k by omega]
  exact h.live

theorem corridor (h : First (tail p i) k) (j : Nat) (l : j<k) :
    Wave p (i+j) (k-j) ∧
    (0<j →
      let s := p (i+1+k)
      resultA p (i+j) (k-j)=s.1 ∧ resultB p (i+j) (k-j)=(s.1 && !s.2)) := by
  have g := wave (shifted h l)
  refine ⟨g,fun u => ?_⟩
  have e : p (i+j)=(false,false) := by
    rw [show i+j=i+1+(j-1) by omega]
    exact h.before (j-1) (by omega)
  dsimp only
  rw [g.first,g.second,e,show i+j+1+(k-j)=i+1+k by omega]
  simp

theorem previousWrite (h : First (tail p i) (k+1)) (l : 0<k) :
    Wave p (i+1) k ∧ Link p i k ∧ Wave p i (k+1) :=
  ⟨wave (next h l),link h,wave h⟩

theorem choose {p : Code} {i j : Nat} (l : i+2≤j) (a : Active (p j))
    (b : ∀u,i<u → u<j → p u=(false,false)) :
    Wave p i (j-i-1) := by
  apply wave
  refine ⟨by omega,fun u e => b _ (by omega) (by omega),?_⟩
  rw [tail,show i+1+(j-i-1)=j by omega]
  exact a

end Rule30.WriteChain.Relay
