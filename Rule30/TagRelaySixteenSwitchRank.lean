import Rule30.TagRelaySixteenSwitchCompile
import Rule30.TagRelayApexRank

/-! The sixteen-slot compiler minimizes the number of merge keys among
all moving programs over the spin, key and wide commands. -/
namespace Rule30.TagRelay.Sixteen.Switch
open HiddenTile.Holly.Home.Four (Nibble)
open Apex.Rank (rank label duplicate Single)

def Op.loss : Op → Bool
  | key b => b
  | _ => false

def losses (p : Program) := (p.map (fun u => u.loss.toNat)).sum

theorem Op.single (u : Op) : Single u.act u.loss := by
  refine ⟨0,15,?_⟩
  cases u with
  | spin n =>
    intro i j diff h
    have hi : (i.val+n)%16=(j.val+n)%16 := congrArg Fin.val h
    exact False.elim (diff (Fin.ext (by omega)))
  | key b =>
    cases b <;> decide +kernel
  | wide b =>
    cases b <;> decide +kernel

private theorem fold (p : Program) (i : Nibble) :
    p.foldl (fun j u => u.act j) i=eval p i := by
  induction p generalizing i with
  | nil => rfl
  | cons u p ih => exact ih _

theorem lower (p : Program) : 16 ≤ rank (eval p) 16+losses p := by
  have h := Apex.Rank.script Op.act Op.loss Op.single p id
  rw [Apex.Rank.identity] at h
  simpa only [fold,id_eq,losses] using h

private theorem add (p q : Program) : losses (p++q)=losses p+losses q := by
  induction p with
  | nil => simp [losses]
  | cons u p ih =>
    simp [losses] at *
    rw [ih,Nat.add_assoc]

set_option maxRecDepth 6000
set_option maxHeartbeats 15000000

theorem slot_loss (merge : Bool) (a b : Nibble) :
    losses (slot merge a b)=if merge && a != b then 1 else 0 := by
  decide +revert +kernel

private theorem first (f : Table) (i : Nibble)
    (h : rep f i≠i) : duplicate f i.val=true := by
  have a : ∀ j : Nibble, List.finRange 16=(List.finRange 16).take j.val ++
      j::(List.finRange 16).drop (j.val+1) := by decide +kernel
  have b : ∀ j k : Nibble, k∈(List.finRange 16).take j.val → k.val<j.val :=
    by decide +kernel
  have c : Apex.Rank.label i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  unfold rep at h
  rw [a i,List.find?_append] at h
  apply (Apex.Rank.seen _ _).mpr
  rw [c]
  cases e : ((List.finRange 16).take i.val).find? (fun j => f j==f i) with
  | none => simp [e] at h
  | some j =>
    have u := List.find?_some e
    exact ⟨j,b i j (List.mem_of_find?_eq_some e),beq_iff_eq.mp u⟩

private theorem upper (f : Table) (n : Nat) (l : n≤16) :
    rank f n+losses (collect f n)≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have a := ih (by omega)
    have c : (label n).val=n := Nat.mod_eq_of_lt (by omega)
    rw [collect]
    split
    · rw [rank]
      split <;> omega
    · rename_i e
      have w := first f (label n) e
      rw [c] at w
      rw [rank,add,slot_loss,w,if_pos rfl]
      split <;> omega

private theorem zero (f : Table) (n : Nat) : losses (place f n)=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [place]
    split
    · rw [add,slot_loss,ih]
      rfl
    exact ih

theorem efficient (f : Table) : rank f 16+losses (compile f)=16 := by
  have a := lower (compile f)
  rw [show eval (compile f)=f from funext (correct f)] at a
  have b := upper f 16 (by decide)
  rw [Nat.add_comm] at a
  unfold compile at *
  rw [add,zero] at *
  omega

theorem optimal (p : Program) : losses (compile (eval p))≤losses p := by
  have a := lower p
  have b := efficient (eval p)
  omega

end Rule30.TagRelay.Sixteen.Switch
