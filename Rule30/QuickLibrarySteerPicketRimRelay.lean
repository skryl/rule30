import Rule30.QuickLibrarySteerPicketRimRigid

namespace Rule30.Quick.Seven.Library.Steer.Picket.Rim
open Vault Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! Bounds for successive arrivals on a strip of stations.
There is no claim that every low propagates. -/

private def layer : Nat → List Nat
  | 0 => [253]
  | 1 => [349,605,861]
  | 2 => [437,501,693,949,1013]
  | 3 => [61,93,221,349,573,605,733,829,989]
  | 4 => [117,181,437,501,629,693,885,949,1013]
  | 5 => [61,93,221,349,445,509,573,605,733,829,957,989,1021]
  | 6 => [61,117,157,181,253,437,445,501,573,629,669,693,765,829,885,925,949,1013]
  | 7 => [61,93,101,117,157,181,221,229,253,349,357,445,501,509,573,605,613,
          629,693,733,741,765,829,861,885,925,957,989,997,1013,1021]
  | _ => []

private theorem layers : ∀i : Fin 8,(layer i.val).all (fun z => z.testBit 2 &&
    (decide (i.val=7) || Cone.anyOf 14 (join 1 4 15 z) 4 10 (layer (i.val+1))))=true :=
  by decide +kernel

variable {x : Row} {m n : Nat}

theorem latency (h : Prefix x 9) (p : x 9=false) : quiet x 8 := by
  have ok (i : Nat) (l : i<8) : Head (run x (4*i)) ∧
      ∃z∈layer i,Has (run x (4*i)) 0 10 z := by
    induction i with
    | zero =>
      refine ⟨fun j e => h j (by omega),253,by simp [layer],?_⟩
      have a : Has x 0 9 253 := h.read (by decide) (by decide +kernel)
      intro j e
      by_cases v : j=9
      · subst j;exact p.symm
      exact a j (by omega)
    | succ i ih =>
      obtain ⟨g,z,d,v⟩ := ih (by omega)
      have c := List.all_eq_true.mp (layers ⟨i,by omega⟩) _ d
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at c
      have a := (v 2 (by decide)).symm.trans c.1
      have b := Cone.choices (g.data v) (c.2.resolve_left (by omega))
      rw [Nat.mul_succ,run_add]
      exact ⟨g.next a,b⟩
  intro i l
  obtain ⟨_,z,d,v⟩ := ok i l
  have c := List.all_eq_true.mp (layers ⟨i,l⟩) _ d
  rw [Bool.and_eq_true] at c
  exact (v 2 (by decide)).symm.trans c.1

theorem after (a : trip x n) (l : m≤n) : trip (run x (4*m)) (n-m) := by
  constructor
  · intro k d
    rw [←run_add,show 4*m+4*k=4*(m+k) by omega]
    exact a.1 _ (by omega)
  rw [←run_add,show 4*m+4*(n-m)=4*n by omega]
  exact a.2

theorem gap (h : Prefix x 9) (a : trip x n) :
    ∃m,trip (up x) m ∧ m+8≤n ∧ n≤m+17955 := by
  obtain ⟨m,l,b⟩ := sooner h a
  have u := (above h).returns b.1
  rw [commute] at u
  have y := (lift _ 2).mp u
  have p := b.2
  rw [commute] at p
  have g := after a (Nat.le_of_lt l)
  have r := hop y p g
  have q : 8≤n-m := by
    by_cases e : n-m<8
    · have v := latency y p _ e
      rw [g.2] at v
      contradiction
    omega
  exact ⟨m,b,by omega,by omega⟩

theorem chain (k : Nat) (h : Prefix x (7*k+2)) (p : x (7*k+2)=false)
    (a : trip x n) : 8*k≤n ∧ n≤17955*k := by
  induction k generalizing x n with
  | zero =>
    by_cases e : 0<n
    · have u : x 2=true := a.1 0 e
      exact False.elim (Bool.noConfusion (u.symm.trans p))
    omega
  | succ k ih =>
    obtain ⟨m,b,l,r⟩ := gap (fun i d => h i (by omega)) a
    have y : Prefix (up x) (7*k+2) := (lift _ _).mpr (fun i d => h i (by omega))
    have q : up x (7*k+2)=false := by
      rw [up,show (7*(k:Int)+2+7)=7*↑(k+1:Nat)+2 by omega]
      exact p
    have z := ih y q b
    omega

end Rule30.Quick.Seven.Library.Steer.Picket.Rim
