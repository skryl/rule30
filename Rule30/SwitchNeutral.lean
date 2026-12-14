import Rule30.SwitchStock

/-!
The empty program and its periodic witness agree at every site.
Any program ending in the same neutral records reaches a common
unused suffix, regardless of the gate results.
-/
namespace Rule30.Switch
open Diagonal.Packets
open Ground (right EqualTo)
open Packet

def base := row neutral false

theorem base_return (i : Int) (hi : i< -24) : right base 16 i=base (i+24) := by
  have h := restart neutral false 1 i (by unfold ray;omega)
  have e : material neutral 1=material neutral 0 := suffix (fun _ => rfl)
  rw [e,show i-ray 1=i+24 by unfold ray;omega] at h
  change _ = row neutral false (i+24)
  rw [row,Forward.put,if_neg (by omega)]
  exact h

theorem base_ready : Ready base 0 false (stitch idle (material neutral 1)) := by
  have h := initial neutral false
  rw [unfold_material] at h
  exact h

theorem base_top (i : Int) (hi : -18≤i) : base i=witness i := by
  by_cases lo : i<0
  · have a := base_ready.load (i+18).toNat (by omega)
    have b := witness_writer (i+18).toNat (by omega)
    rw [show 0-18+↑(i+18).toNat=i by omega] at a
    rw [show -18+↑(i+18).toNat=i by omega] at b
    exact a.symm.trans b
  rw [witness_top _ (by omega)]
  by_cases h : i=0
  · subst i;exact base_ready.value
  exact blank _ _ _ (by omega)

theorem identify : base=witness := by
  have f (n : Nat) : ∀ i ≥ -18-(n:Int), base i=witness i := by
    induction n with
    | zero => simpa using base_top
    | succ n ih =>
      intro i hi
      by_cases hi' : -18-(n:Int)≤i
      · exact ih _ hi'
      by_cases lo : i< -24
      · apply Spatial.cancel (t:=16) (fun _ _ _ => ih _ (by omega))
        rw [base_return _ lo,returns _ lo,ih _ (by omega)]
      apply Spatial.cancel (t:=11) (fun _ _ _ => ih _ (by omega))
      have a := base_ready.start.load (i+24).toNat (by omega)
      have b := witness_reader (i+24).toNat (by omega)
      rw [show 0-24+↑(i+24).toNat=i by omega] at a
      rw [show -24+↑(i+24).toNat=i by omega] at b
      exact a.symm.trans b
  funext i
  exact f (-i).toNat _ (by omega)

def Ends (p : Program) (n : Nat) := ∀ k, n≤k → p k=idle

def pad (xs : List Card) : Program := fun k => xs[k]?.getD idle

theorem padded (xs : List Card) : Ends (pad xs) xs.length := by
  intro k hk
  simp [pad,List.getElem?_eq_none hk]

theorem join_stock {p : Program} {n : Nat} (h : Ends p n) (x : Bool) :
    EqualTo (right (row p x) (16*n)) (right stock (16*n)) (-80-24*n) := by
  have e : material p n=material neutral 0 := suffix (fun _ => h _ (by omega))
  intro i hi
  rw [restart _ _ _ _ (by unfold ray;omega),e]
  have g : base (i-ray n)=material neutral 0 (i-ray n) := by
    rw [base,row,Forward.put,if_neg (by unfold ray;omega)]
  rw [← g,identify,matching _ (by unfold ray;omega),rotated]
  exact shifted (by unfold ray;omega)

theorem stable {p : Program} {n : Nat} (h : Ends p n) (x : Bool) (k : Nat) :
    eval p x (n+k)=eval p x n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,eval,h _ (by omega),idle_act,ih]

end Rule30.Switch
