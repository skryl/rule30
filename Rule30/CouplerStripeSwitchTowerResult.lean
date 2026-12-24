import Rule30.CouplerStripeSwitchTowerArray
import Rule30.CouplerStripeSwitchTowerRead

/-! Single-bit activation at fixed addresses and unbounded
propagation of a comparison result into further repeated writes. -/
namespace Rule30.WriteChain.Switch.Tower
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Quartet (reg delta Engine)
open Clock (Returns)

theorem many (k d : Nat) :
    ∃n,slow n 0=true ∧ compare 0 n 0=false ∧
      (∀i : Int,i≠0 → slow n i=compare 0 n i) ∧
      tap k+↑d<offset n+237 ∧
      (∀m,0<m → m≤k → Active m n) ∧
      ∀m,0<m → ∀s t,settles (compare 0 n) 57 m≤s →
        settles (slow n) (offset n+237) m≤t →
        Changes (compare 0 n) (slow n) (pos (compare 0 n) 57 m)
          (pos (slow n) (offset n+237) m) s t 0 (2*span m) := by
  let n := (tap k).toNat+d
  obtain ⟨a,b,c⟩ := single n
  obtain ⟨e,f⟩ := all k d n (Nat.le_refl _)
  exact ⟨n,a,b,c,e,f,fun _ p _ _ h g => pair n p h g⟩

def resultAt (k l m : Nat) := pos (compare k l) (root k l) m
def beginAt (k l m : Nat) := settles (compare k l) (root k l) m
def trace (k l m s : Nat) := reg (compare k l) (resultAt k l m) s

theorem identify (k l a b m s t : Nat) (p : 0<m)
    (d : beginAt k l m≤s) (e : beginAt a b m≤t)
    (same : (∀i,i<2*span m → trace k l m s i=trace a b m t i) ∨
      (∀i,i<2*span m → delta (trace k l m s) i=delta (trace a b m t) i)) :
    k≤l ↔ a≤b := by
  have z := (answer k l).infer (answer a b) p (s:=s) (t:=t) d e same
  simpa using z

end Rule30.WriteChain.Switch.Tower
