import Rule30.BobbinRelayRailTwinStageTurnGatedParityReturnMemory

/-!
Intrinsic boundaries are unique. The same trimmed physical word on any two
unbounded runs identifies both inputs, the literal and the exact elapsed time.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {y : Row} {u v : Text} {a z : Int}

theorem leftmost (p : Envelope y a u) (q : Envelope y z v)
    (h : a%2=1) (g : z%2=1) : a≤z := by
  apply Int.le_of_not_gt
  intro l
  have t := q.2.1 0
  have s := q.2.1 1
  rw [p.1 _ (by omega),show (z+↑(0:Nat))%2=1 by omega] at t
  rw [p.1 _ (by omega),show (z+↑(1:Nat))%2=0 by omega] at s
  have r := (WriteChain.Strip.cutPositive v).mpr ⟨t.symm,s.symm⟩
  have b := congrArg List.length (WriteChain.Strip.join v)
  rw [WriteChain.Strip.padSize,q.2.2.1] at b
  omega

theorem canonical (p : Envelope y a u) (q : Envelope y z v)
    (h : a%2=1) (g : z%2=1) : a=z ∧ u=v := by
  have l := Int.le_antisymm (leftmost p q h g) (leftmost q p g h)
  subst z
  exact ⟨rfl,p.2.2.2.eq q.2.2.2 (fun i => (p.2.1 i).symm.trans (q.2.1 i))⟩

def Carries (y : Row) (u : Text) := ∃a : Int,a%2=1 ∧ Envelope y a u

theorem present {N i j : Nat} (p : i≤N) (q : j≤N) (c : Bool) (t : Nat) :
    Carries (Rule30.run (initial N i j c) t) (record N i j c t) := by
  refine ⟨_,?_,(orbit p q c).1 t⟩
  have e := aligned j c
  unfold location
  omega

theorem only {N i j : Nat} {c : Bool} {t : Nat} (p : i≤N) (q : j≤N)
    (h : Carries (Rule30.run (initial N i j c) t) u) :
    record N i j c t=u := by
  obtain ⟨_,g,v⟩ := present p q c t
  obtain ⟨_,r,w⟩ := h
  exact (canonical v w g r).2

theorem physical {i j m n t s : Nat} {c f : Bool}
    (p : Carries (Rule30.run (initial (i+j) i j c) t) u)
    (q : Carries (Rule30.run (initial (m+n) m n f) s) u) :
    i=m ∧ j=n ∧ c=f ∧ t=s :=
  persistent ((only (by omega) (by omega) p).trans (only (by omega) (by omega) q).symm)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
