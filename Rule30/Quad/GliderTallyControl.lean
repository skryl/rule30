import Rule30.Quad.GliderTallySeed
import Rule30.Quad.GliderTallyAdjust
import Rule30.Quad.GliderTallyCharge

/-! At the arithmetic stage a literal copy of the preceding answer
has causal force. These single-cell interventions test that force.
The ordinary program uses only the unedited path. -/
namespace Rule30.Quad.Glider.Tally
open Ruler Packet
open Table (Reach)

def flip (x : Row) (i : Int) := Courier.set x i (!x i)

variable {x : Row} {j : Int} {s : Stream} {c : Card} {q v : Bool} {n w i t : Nat}

theorem flipped (h : Has x j n w) (i : Nat) :
    Has (flip x (j+i)) j n (w ^^^ (1 <<< i)) := by
  intro k hk
  rw [Nat.testBit_xor,h k hk,Nat.one_shiftLeft,Nat.testBit_two_pow,flip,Courier.set]
  by_cases e : k=i
  · simp [e]
  simp [e,Ne.symm e,show j+↑k≠j+↑i by omega]

theorem Machine.alter (h : Machine x j q s) (p : s 0=c)
    (r : Reach (Tally.alter c q i) (exitAt v t)) (e : (phase q+t)%46=phase v%46) :
    Done (flip x (j-2524+i)) (j-2524) t v (rest s 1) := by
  have m : Mark x (j-2524+2524) q := by rw [Int.sub_add_cancel];exact h.mark
  have f := h.bank.first
  rw [p] at f
  have u := r (flipped (Has.append f m) i)
  simp only [Tally.alter,exitAt,Nat.add_sub_cancel_left] at u
  exact handoff (h.bank.tail.keep (by intro k hk;rw [flip,Courier.set,if_neg (by omega)])) u.1 u.2 e

theorem Machine.suppress (h : Machine x j true s) (p : s 0=.gain) :
    x (j-57)=true ∧ Done x (j-2524) 1955 false (rest s 1) ∧
    Done (Courier.set x (j-57) false) (j-2524) 1909 false (rest s 1) := by
  have z := h.alter p suppressPass (by decide)
  have b := h.bank.first.active.2
  rw [show j-2524+2467=j-57 by omega] at b
  rw [show j-2524+↑(2467:Nat)=j-57 by omega,flip,b] at z
  exact ⟨b,by have a := h.step;rw [p] at a;exact a,z⟩

theorem Machine.keep (h : Machine x j false s) (p : s 0=.spend) :
    x (j-89)=false ∧ Done x (j-2524) 1909 true (rest s 1) ∧
    Done (Courier.set x (j-89) true) (j-2524) 1955 true (rest s 1) := by
  have z := h.alter p keepPass (by decide)
  have b := h.bank.first.active.1
  rw [show j-2524+2435=j-89 by omega] at b
  rw [show j-2524+↑(2435:Nat)=j-89 by omega,flip,b] at z
  exact ⟨b,by have a := h.step;rw [p] at a;exact a,z⟩

theorem Machine.charge (h : Machine x j true s) (p : s 0=.spend) :
    x (j-89)=true ∧ Done x (j-2524) 1932 true (rest s 1) ∧
    Done (Courier.set x (j-89) false) (j-2524) 1886 true (rest s 1) := by
  have z := h.alter p chargePass (by decide)
  have b := h.bank.first.active.1
  rw [show j-2524+2435=j-89 by omega] at b
  rw [show j-2524+↑(2435:Nat)=j-89 by omega,flip,b] at z
  exact ⟨b,by have a := h.step;rw [p] at a;exact a,z⟩

/-- The control copy on the *next* record was zero at launch.
On arrival, changing it alone cancels the addition. -/
theorem Machine.increment (h : Machine x j false s)
    (p : s 0=.probe false false) (g : s 1=.gain) :
    let y := frame x 1955
    x (j-2581)=false ∧ y (j-2581)=true ∧
    Machine (frame x 3910) (j-5048) false (rest s 2) ∧
    Machine (frame (Courier.set y (j-2581) false) 1909) (j-5048) false (rest s 2) := by
  have a := h.step.ready
  rw [p] at a
  change Machine (frame x 1955) (j-2524) true (rest s 1) at a
  obtain ⟨v,r,u⟩ := a.suppress g
  have b := h.bank.tail.first.active.2
  rw [show j-2524-2524+2467=j-2581 by omega] at b
  rw [show j-2524-57=j-2581 by omega] at u v
  rw [show j-2524-2524=j-5048 by omega,rest_add] at u r
  dsimp only
  rw [show 3910=1955+1955 by decide,add]
  exact ⟨b,v,r.ready,u.ready⟩

end Rule30.Quad.Glider.Tally
