import Rule30.QuickLibrarySteerPicketCutoffPeriodic

namespace Rule30.Quick.Seven.Library.Steer.Picket.Cutoff
open Vault Rim Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! A finite packed scanner suffices for this particular physical
alarm. The bound has a large fixed term and is not a practical
simulation recommendation. -/

def probe : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,k,z => !z.testBit k || probe n (k-4) (evolve z 4)

def raster (x : Row) (n : Nat) : Nat :=
  pack (fun i => x (2-↑(4*n:Nat)+i)) (8*n+1)

def scan (x : Row) (n : Nat) := probe n (4*n) (raster x n)

variable {x : Row} {n m w p k z : Nat}

theorem probe_exact (d : Has x (2-(k:Int)) m z) (l : 4*n≤k)
    (r : k+4*n<m) : probe n k z=true ↔ ∃i<n,run x (4*i) 2=false := by
  induction n generalizing x k m z with
  | zero => simp [probe]
  | succ n ih =>
    have e := d k (by omega)
    rw [show (2:Int)-↑k+↑k=2 by omega] at e
    have a := d.after (m:=m-8) 4 (by omega)
    rw [show (2:Int)-↑k+↑(4:Nat)=2-↑(k-4:Nat) by omega] at a
    rw [probe,Bool.or_eq_true,Bool.not_eq_true',e,ih a (by omega) (by omega)]
    constructor
    · rintro (q|⟨i,u,q⟩)
      · exact ⟨0,by omega,q⟩
      refine ⟨i+1,by omega,?_⟩
      rw [show 4*(i+1)=4+4*i by omega,run_add]
      exact q
    rintro ⟨i,u,q⟩
    cases i with
    | zero => exact Or.inl q
    | succ i =>
      rw [show 4*(i+1)=4+4*i by omega,run_add] at q
      exact Or.inr ⟨i,by omega,q⟩

theorem scan_exact (x : Row) (n : Nat) :
    scan x n=true ↔ ∃i<n,run x (4*i) 2=false := by
  have d : Has x (2-↑(4*n:Nat)) (8*n+1) (raster x n) := by
    intro i l
    simp [raster,pack_bit,l]
  exact probe_exact d (Nat.le_refl _) (by omega)

theorem scanner (h : Head x) (e : East x w p) :
    scan x (deadline w p)=true ↔ ∃t,alarm x t := by
  rw [scan_exact,finite h e]

theorem linear (w p : Nat) :
    deadline w p ≤ 134^29+17955*(w+p) := by
  unfold deadline horizon levels
  omega

/-- A packed variable prefix starts at site 2. The packed eastern
period has one more bit than the value in `extra`. -/
structure Description where
  width : Nat
  payload : Nat
  extra : Nat
  cycleBits : Nat

namespace Description

def row (d : Description) : Row := fun i =>
  if i<2 then stock i
  else if i<2+d.width then d.payload.testBit (i-2).toNat
  else d.cycleBits.testBit ((i-2-d.width).toNat%(d.extra+1))

def bound (d : Description) := deadline (2+d.width) (d.extra+1)
def reports (d : Description) := scan d.row d.bound

theorem head (d : Description) : Head d.row := by
  intro i l
  rw [row,if_pos l]

theorem east (d : Description) : East d.row (2+d.width) (d.extra+1) := by
  refine ⟨by omega,?_⟩
  intro i l
  rw [row,if_neg (by omega),if_neg (by omega),row,if_neg (by omega),if_neg (by omega)]
  rw [show (i+↑(d.extra+1:Nat)-2-d.width).toNat=(i-2-d.width).toNat+(d.extra+1) by omega,
    Nat.add_mod_right]

theorem exact (d : Description) : d.reports=true ↔ ∃t,alarm d.row t :=
  scanner d.head d.east

end Description

theorem transfer {α : Type} (encode : α → Description) (target : α → Prop)
    (equiv : ∀a,target a ↔ ∃t,alarm (encode a).row t) (a : α) :
    (encode a).reports=true ↔ target a :=
  (Description.exact _).trans (equiv a).symm

end Rule30.Quick.Seven.Library.Steer.Picket.Cutoff
