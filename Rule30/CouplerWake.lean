import Rule30.CouplerWakeTable

/-! Repeated sampling of the fourth eastern site. A qualified low
forces a first station contact three or nine ticks later. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open Plan.Packed
namespace Wake

def Armed (x : Row) (b : Int) (p : Nat) :=
  Lower x b p ∧ ∃ z<8192, fits (p%13) z ∧ Has x (b+1) 13 z

def Ready (x : Row) (b : Int) := Lower x b 11 ∧ Has x (b+1) 8 0x16

variable {x : Row} {b : Int} {p z k n : Nat}

private theorem single (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i hi
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

private theorem reflects (l : Lower x b p) (h : Has x (b+1) n z) (r : 0<n) :
    quiet p z=true ↔ ¬hit x b := by
  have i := h 0 r
  rw [Int.natCast_zero,Int.add_zero] at i
  rw [quiet,hit,l.current,i]
  cases clock p <;> cases x (b+1) <;> decide

private theorem sent (l : Lower x b p) (h : Has x (b+1) n z) (r : k<n)
    (s : send p z k=true) : First x b k := by
  induction k generalizing p x n z with
  | zero =>
    rw [send,Bool.not_eq_true'] at s
    refine ⟨?_,fun u h => by omega⟩
    apply Classical.byContradiction
    intro a
    have q := (reflects l h r).mpr a
    rw [s] at q
    contradiction
  | succ k ih =>
    rw [send,Bool.and_eq_true] at s
    have d := (reflects l h (by omega)).mp s.1
    have i := single x b
    rw [l.current] at i
    have a := ih (l.next d) ((i.append h).after (m:=n-1) 1 (by omega)) (by omega) s.2
    rw [show k+1=1+k by omega,First,run_add]
    refine ⟨a.1,?_⟩
    intro u hu
    cases u with
    | zero => exact d
    | succ u => rw [Nat.add_comm,run_add]; exact a.2 u (by omega)

theorem Ready.arm (a : Ready x b) : Armed x b 11 := by
  let f := fun i : Nat => x (b+1+↑(8:Nat)+↑i)
  let y : Fin 32 := ⟨pack f 5,pack_lt f 5⟩
  have h : Has x (b+1+↑(8:Nat)) 5 y.val := by
    intro i hi
    simp [y,pack_bit,hi,f]
  have small : ∀ u : Fin 32, join 1 8 0x16 u.val < 8192 := by decide +kernel
  exact ⟨a.1,_,small y,start y,a.2.append h⟩

private theorem accepted (a : Armed x b p) :
    ∃ z, good (p%13) z ∧ Has x (b+1) 13 z ∧ z.testBit 3=x (b+4) := by
  obtain ⟨_,z,h,⟨e,t⟩,u⟩ := a
  have g := table ⟨p%13,by omega⟩ ⟨z/8,by omega⟩ t
  change good (p%13) (word (p%13) (z/8)) at g
  rw [e] at g
  exact ⟨z,g,u,by rw [u 3 (by decide),show b+1+↑(3:Nat)=b+4 by omega]⟩

theorem Armed.dark (a : Armed x b p) : ¬hit x b := by
  obtain ⟨_,g,u,_⟩ := accepted a
  exact (reflects (a.1.phase (u:=p%13) (by omega)) u (by decide)).mp g.1

theorem Armed.trigger (a : Armed x b p) (q : enabled (p%13) (x (b+4))=true) :
    First x b (11-p%13) := by
  obtain ⟨_,g,u,e⟩ := accepted a
  rw [←e] at q
  exact sent (a.1.phase (u:=p%13) (by omega)) u (by omega) (g.2.1 q)

theorem Armed.next (a : Armed x b p) (q : enabled (p%13) (x (b+4))=false) :
    Armed (step x) b (p+1) := by
  obtain ⟨z,g,u,e⟩ := accepted a
  rw [←e] at q
  let y := x (b+1+↑(13:Nat))
  have j := g.2.2 q y
  rw [show (p%13+1)%13=(p+1)%13 by omega] at j
  refine ⟨a.1.next a.dark,advance (p%13) z y,Nat.mod_lt _ (by decide),j,?_⟩
  have i := single x b
  rw [(a.1.phase (u:=p%13) (by omega)).current] at i
  have v := (i.append (u.append (single x _))).after (m:=13) 1 (by decide)
  intro k hk
  rw [advance,show 8192=2^13 by decide,Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and]
  exact v _ hk

end Wake
end Rule30.Coupler
