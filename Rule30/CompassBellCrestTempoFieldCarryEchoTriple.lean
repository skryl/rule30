import Rule30.CompassBellCrestTempoFieldCarryEchoChange

/-! On the three-letter code the lag-three discrepancy repeats each data bit
exactly three times. This holds across every return and even between adjacent ones. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
open Pulse (Word)
open Recur
open Choral


open Lilt (pulse)
open Peal (deck atTurn)

def Coded (m : Menu) := m 2=false ∧ ∀j,m (3*j)=true ∧ m (3*j+1)=false
def channel (w : Word) := Chime.menu (deck w)
def slot (n k : Nat) := atTurn n≤k ∧ k<atTurn n+3
def packet (n t : Nat) := ∃k,slot n k ∧ t=pulse k

variable {m : Menu} {r : Nat → Row} {a : Bool} {k n i : Nat}

theorem coded (w : Word) : Coded (channel w) := by
  constructor
  · rw [channel,deck,Peal.control,if_pos (by decide)]
    rfl
  intro j
  constructor
  · rw [channel,deck,Peal.control,if_neg (by omega),Chime.tick,decide_eq_true_eq]
    omega
  rw [channel,deck,Peal.control,if_neg (by omega),Chime.tick,decide_eq_false_iff_not]
  omega

theorem parity (h : Pattern r (emits m a)) (j : Nat) :
    Lilt.missed r (pulse (j+3)) ↔ (m (j+1)^^m (j+2)^^m (j+3))=false := by
  rw [third,h.changed (by omega),Nat.add_sub_cancel,emits,emits,Recur.state,
    Recur.state,Recur.state]
  cases Recur.state m a (j+1) <;> cases m (j+1) <;> cases m (j+2) <;> cases m (j+3) <;> decide

theorem three (h : Pattern r (emits m a)) (u : Coded m) (l : 3≤k) :
    Lilt.missed r (pulse k) ↔ m (3*((k-2)/3)+2)=true := by
  let j := (k-2)/3
  have p := u.2 j
  have q := u.2 (j+1)
  have d := parity h (k-3)
  rw [Nat.sub_add_cancel l] at d
  rw [d]
  change _ ↔ m (3*j+2)=true
  rcases show k=3*j+2 ∨ k=3*j+3 ∨ k=3*j+4 by unfold j;omega with t|t|t
  · rw [show k-3+1=3*j by omega,show k-3+2=3*j+1 by omega,t,p.1,p.2]
    cases m (3*j+2) <;> decide
  · rw [show k-3+1=3*j+1 by omega,show k-3+2=3*j+2 by omega,show k=3*(j+1) by omega,
      p.2,q.1]
    cases m (3*j+2) <;> decide
  rw [show k-3+1=3*j+2 by omega,show k-3+2=3*(j+1) by omega,
    show k=3*(j+1)+1 by omega,q.1,q.2]
  cases m (3*j+2) <;> decide

theorem content (h : Pattern r (emits m a)) (u : Coded m) (s : slot n k) :
    Lilt.missed r (pulse k) ↔ m (atTurn n)=true := by
  unfold slot atTurn at s
  rw [three h u (by omega),show 3*((k-2)/3)+2=atTurn n by unfold atTurn;omega]

theorem all (h : Pattern r (emits m a)) (u : Coded m) (t : Nat) :
    Lilt.missed r t ↔ ∃n,m (atTurn n)=true ∧ packet n t := by
  constructor
  · intro g
    obtain ⟨k,l,rfl⟩ := h.slots ((third r _).mp g)
    have p : 5≤k := by
      by_cases q : 5≤k
      · exact q
      rw [three h u l,show 3*((k-2)/3)+2=2 by omega,u.1] at g
      contradiction
    let n := (k-5)/3
    have c : slot n k := by unfold slot n atTurn;omega
    exact ⟨n,(content h u c).mp g,k,c,rfl⟩
  rintro ⟨n,l,k,c,rfl⟩
  exact (content h u c).mpr l

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
