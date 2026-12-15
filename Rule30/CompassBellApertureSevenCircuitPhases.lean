import Rule30.CompassBellApertureSevenCircuitOrder

namespace Rule30.Watched.Control.Seven.Edge.Duet.Loop
open ScanHead

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

theorem dataAddress (t : Scan.Time) (b : Bool) :
    let x := Scan.binary b false
    Edge.reader.addr (.dc t x x)=27+58*t.val+15*b.toNat := by
  decide +revert +kernel

theorem selectedPhase (a b : Bool) (p : Port) :
    (selected a b p).val=27+58*((726+tickAt p)%7)+15*(operand a b p).toNat := by
  rw [selected,address,Tag.Table.slot]
  dsimp only
  rw [Nat.mod_eq_of_lt (Edge.reader.inside _ _),Tag.Table.position,
    show Edge.reader.boundary 0=0 by rfl,Nat.zero_add]
  exact dataAddress _ _

theorem phaseOfHead (N : Nat) (a b : Bool) :
    let w := source N a b
    ∃ j : Nat → Port → Nat,
      (∀ n<N,∀ p,
        let s := iterateSource CTS.next (start w) (j n p)
        (tape w).length≤j n p ∧ s.tape.head?=some true ∧
          s.phase.val=27+58*((726+tickAt p)%7)+15*(operand a b p).toNat ∧
          ∀ i≤j n p, ¬Edge.reader.Mark (iterateSource CTS.next (start w) i)) ∧
      (∀ n<N,∀ m<N,∀ p q,n<m ∨ n=m ∧ p<q → j n p<j m q) := by
  obtain ⟨_,j,h,t⟩ := generatedCommands N a b
  refine ⟨j,?_,t⟩
  intro n l p
  obtain ⟨u,v,r⟩ := h n l p
  refine ⟨u,v.2.1,(congrArg Fin.val v.1).trans (selectedPhase a b p),?_⟩
  intro i e
  by_cases k : i=j n p
  · subst i
    intro f
    have m : (selected a b p).val=4 :=
      congrArg Fin.val (v.1.symm.trans f.1)
    rw [selectedPhase] at m
    omega
  exact r _ (by omega)

theorem afterTape {N : Nat} (a b : Bool) (h : 0<N) (d : Nat)
    (m : Edge.reader.Mark (iterateSource CTS.next (start (source N a b)) d)) :
    (tape (source N a b)).length+14*N≤d := by
  obtain ⟨j,g,t⟩ := phaseOfHead N a b
  have add (n : Nat) (u : n<N) (p : Port) : j n 0+p.val≤j n p := by
    obtain ⟨k,v⟩ := p
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      let q : Port := ⟨k,by omega⟩
      have a : j n 0+k≤j n q := ih q.isLt
      have c := t n u n u q ⟨k+1,v⟩ (.inr ⟨rfl,show k<k+1 by omega⟩)
      dsimp only
      omega
  have first (n : Nat) (u : n<N) :
      (tape (source N a b)).length+14*n≤j n 0 := by
    induction n with
    | zero => exact (g 0 u 0).1
    | succ n ih =>
      have x := ih (by omega)
      have y : j n 0+13≤j n 13 := add n (by omega) 13
      have z := t n (by omega) (n+1) u 13 0 (.inl (by omega))
      omega
  have x := first (N-1) (by omega)
  have y : j (N-1) 0+13≤j (N-1) 13 := add _ (by omega) 13
  have z : j (N-1) 13<d := Nat.lt_of_not_ge (fun l =>
    (g (N-1) (by omega) 13).2.2.2 d l m)
  omega

end Rule30.Watched.Control.Seven.Edge.Duet.Loop
