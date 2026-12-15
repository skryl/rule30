import Rule30.ForwardLoomRecallMark

/-! A one-cell intervention in the distant archive. An earlier
split on the intended ray triggers the low. If the words agree
through that symbol, the rail has already closed. -/
namespace Rule30.ForwardLoom.Recall
open Seam Watched.Control
open Motion.Vault.Ray (readout)

def toggle (x j : Nat) := x ^^^ (2^j)
def reverseAt (X : Row) (j : Nat) : Row :=
  fun i => if i=1+↑j then !(X i) else X i

theorem change (p : Rail) (x j : Nat) :
    reverseAt (build p x) j=build p (toggle x j) := by
  funext i
  rw [reverseAt]
  by_cases g : i≤0
  · rw [if_neg (by omega),build,build,if_pos g,if_pos g]
  obtain ⟨l,rfl⟩ : ∃l : Nat,i=1+↑l := ⟨(i-1).toNat,by omega⟩
  rw [right,right,toggle,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases e : j=l
  · subst j;simp
  simp [e,Ne.symm e];omega

variable {x y z r : Nat} (h : Probe.Split x y r) (a : Probe.extra x y r=false)
include h a

theorem late (g : ∀u<r+1,readout x u=readout z u) (t : Nat) :
    run (build (Probe.west x y r) z) t 0=run (Probe.source x y r) t 0 := by
  let p := Probe.west x y r
  let X := Probe.source x y r
  let Z := build p z
  have f : LeftOf (run X (r+1)) (run Z (r+1)) (↑(r+1:Nat)) :=
    Probe.common_until g p _ (Nat.le_refl _)
  by_cases l : t<r+1
  · exact (Probe.common_until g p t (by omega) 0 (by omega)).symm
  by_cases m : t≤2*r+1
  · rw [show t=r+1+(t-(r+1)) by omega,run_add,run_add _ (r+1)]
    exact (f.propagate _ 0 (by omega)).symm
  have c : LeftOf (run X (2*r+1)) (run Z (2*r+1)) 0 := by
    rw [show 2*r+1=r+1+r by omega,run_add,run_add _ (r+1)]
    exact fun i e => f.propagate _ i (by omega)
  have o : LeftOf (run Z (2*r+1)) (run X (2*r+1)) 0 := fun i e => (c _ e).symm
  have b (j : Nat) : run (run X (2*r+1)) j 0=true := by
    rw [←run_add];exact h.signal.2.2.2 _ (by rw [a,Probe.stop,Bool.toNat_false];omega)
  rw [show t=2*r+1+(t-(2*r+1)) by omega,run_add,run_add _ (2*r+1)]
  exact Probe.shut o b _ 0 (by decide)

end Rule30.ForwardLoom.Recall
