import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowContact
import Rule30.TwoResidueShape

/-! An external pair of probes can reuse the same input twice. The first trip returns the number unchanged and picks a finite table entry. The second uses that entry. No number or quotient is loaded by the observer. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

def move (y : Row) (p : Point) := view y p.1 p.2

def fetch (y : Row) (d : Nat) (z : Nat) (p : Point) :=
  transit y d d (residual d z) z p

def select (M : Machine) (z : Nat) := M.lookup (residual M.d z)

def order (M : Machine) (z : Nat) : Line :=
  (select M z).getD ⟨M.d,residual M.d z⟩

def execute (y : Row) (M : Machine) (p : Point) (z : Nat) (q : Point) :=
  let e := order M z
  transit (move y p) M.d e.a e.b z q

def cycle (y : Row) (M : Machine) (u : Point) :=
  ∃z p q, fetch y M.d z p ∧ execute y M p z q ∧ u=Paths.join p q

def stop (y : Row) (M : Machine) (p : Point) :=
  ∃z, fetch y M.d z p ∧ select M z=none

variable {M : Machine} {i d z : Nat} {y : Row} {p q : Point}

theorem fetchAny (h : 0<d) (g : admits y d i) : ∃z p,fetch y d z p :=
  ⟨complement d i,_,(visits h g).mpr ⟨rfl,rfl⟩⟩

theorem fetchLaw (h : 0<d) (g : admits y d i) (e : fetch y d z p) :
    z=complement d i ∧ residual d z=i%d ∧ 0<p.1 ∧ admits (move y p) d i := by
  obtain ⟨_,k,u,t⟩ := effect h g e
  rw [k,Nat.add_comm,Nat.mod_add_div] at t
  exact ⟨((visits h g).mp e).1,k,u,t⟩

theorem decoded (g : admits y M.d i) (e : fetch y M.d z p) :
    select M z=M.lookup i := by
  have v := (fetchLaw M.pos g e).2.1
  unfold select
  rw [v]
  unfold Machine.lookup
  simp only [Nat.mod_mod]

theorem alarm (g : admits y M.d i) : (∃p,stop y M p) ↔ M.done i := by
  constructor
  · rintro ⟨p,z,v,e⟩
    exact (decoded g v).symm.trans e
  intro h
  obtain ⟨z,p,v⟩ := fetchAny M.pos g
  exact ⟨p,z,v,(decoded g v).trans h⟩

theorem executeAny (g : admits y M.d i) (e : fetch y M.d z p) : ∃q,execute y M p z q := by
  have l := fetchLaw M.pos g e
  exact ⟨_,(visits M.pos l.2.2.2).mpr ⟨l.1,rfl⟩⟩

theorem executed (g : admits y M.d i) (e : fetch y M.d z p) (v : execute y M p z q) :
    0<q.1 ∧ admits (move (move y p) q) M.d (M.next i) := by
  have t := fetchLaw M.pos g e
  have w := (effect M.pos t.2.2.2 v).2.2
  have k : (order M z).a*(i/M.d)+(order M z).b=M.next i := by
    rw [order,decoded g e,Machine.next]
    cases M.lookup i with
    | none =>
      change M.d*(i/M.d)+residual M.d z=i
      rw [t.2.1,Nat.add_comm,Nat.mod_add_div]
    | some => rfl
  rw [k] at w
  exact w

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
