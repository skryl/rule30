import Rule30.BobbinLogicTailPrimeEpochSwitchScanSession

/-! Repeated guarded rewrite, readback and arbitrarily many writes on
fresh independent data cells. Each pair of programs differs only at
site -1. At every physical destination the old value is q i, and one
tick later it has been XORed with the preceding live output. -/

namespace Rule30.WriteChain.Scan.Relay

set_option maxHeartbeats 5000000

theorem finite (x y : Bool) {u v : Nat → Bool} {n : Nat}
    (h : ∀j, j<n → u j=v j) (outer : Row) :
    strip (program x y u) (n+2) outer = strip (program x y v) (n+2) outer := by
  apply localized
  intro i hi
  match i with
  | 0 | 1 => rfl
  | 2 => rw [program,program,h 0 (by omega)]
  | j+3 => rw [program,program,h j (by omega),h (j+1) (by omega)]

/-- At tick t+1 the second pair is read under the computed state
(!c,c), then at t+2 the modified pair is read under a high control.
At t+3 its new contribution is on ray five. -/
theorem readAgain (c x y : Bool) (q : Nat → Bool) (n k : Nat) (outer : Row) :
    let w := device (program x y q) (n+2) outer
    let t := 4^(n+2)*k
    front w c 3 (t+1)=(!c,c) ∧
      cell w c 3 (t+1)=(x,y) ∧
      cell w c 3 (t+2)=(!x,y ^^ (c && !x)) ∧
      w c (t+2) 3=true ∧
      w c (t+3) 5=(y ^^ (c || x)) := by
  obtain ⟨a,b⟩ := sessions (program x y q) c (n+2) k outer
  obtain ⟨g,h,p,s⟩ := decision c x y q
  refine ⟨(a.states 1 (by omega)).trans g,a.cells 1 (by omega),
    (b.cells 1 (by omega)).trans h,?_,?_⟩
  · exact (congrArg Prod.fst (b.states 1 (by omega))).trans p
  exact (congrArg Prod.fst (b.states 2 (by omega))).trans s

/-- Each subsequent destination is the immediate physical recipient of
the preceding result, using an intervening selector of zero. -/
theorem relay (c x y : Bool) (q : Nat → Bool) (n k : Nat) (outer : Row) :
    let w := device (program x y q) (n+2) outer
    let t := 4^(n+2)*k
    ∀i, i<n →
      let j := 5+2*i
      let s := t+i+3
      w c s j=carry c x y q i ∧
      w c s (j+1)=false ∧
      w c s (j+2)=q i ∧
      w c (s+1) (j+2)=(q i ^^ carry c x y q i) := by
  let w := device (program x y q) (n+2) outer
  let t := 4^(n+2)*k
  obtain ⟨a,b⟩ := sessions (program x y q) c (n+2) k outer
  dsimp only
  intro i hi
  have before : front w c (1+2*(i+3)) (t+(i+3))=(q i,false) :=
    (a.states _ (by omega)).trans (waiting _ _ _ _ _)
  rw [front,show 1+2*(i+3)=5+2*i+2 by omega,
    show 5+2*i+2-1=5+2*i+1 by omega,show t+(i+3)=t+i+3 by omega] at before
  have atRay (j : Nat) (hj : j≤n) :
      w c (t+j+3) (5+2*j)=carry c x y q j := by
    have e := (congrArg Prod.fst (b.states (j+2) (by omega))).trans (propagate c x y q j)
    change w c (t+1+(j+2)) (1+2*(j+2))=_ at e
    rwa [show t+1+(j+2)=t+j+3 by omega,show 1+2*(j+2)=5+2*j by omega] at e
  refine ⟨atRay _ (by omega),congrArg Prod.snd before,congrArg Prod.fst before,?_⟩
  have e := atRay (i+1) hi
  rwa [show t+(i+1)+3=t+i+3+1 by omega,show 5+2*(i+1)=5+2*i+2 by omega,carry] at e

end Rule30.WriteChain.Scan.Relay
