import Rule30.ForwardLoomBraidDuplexPulse

/-! The intervention response also holds for a finite embedded patch.
For input 00101 the physical middle bit and the physical depth-two
result appear at site −28. Editing the first changes the second. -/
namespace Rule30.ForwardLoom.Braid.Duplex

theorem finiteResponse {x : Row} {p : Plan} {k n : Nat} (h : Contains x p n) (u : k+5≤n) :
    let i := site k-28
    run (pulse (run x (12*k+50)) i) 7 i=(run x (12*k+57) i ^^
      sensitive (p k) (p (k+1)) (p (k+2)) (p (k+3)) (p (k+4))) := by
  have e : run x (12*k+57) (site k-28)=run (board p x) (12*k+57) (site k-28) := by
    rw [finiteSecond h u,second]
  dsimp only
  rw [e,←response p x k]
  apply light_cone
  intro j l _
  unfold site at l
  rw [pulse,pulse,edit,edit]
  split
  · apply congrArg Bool.not
    apply light_cone
    intro m f _
    unfold site at f
    exact agrees h m (by omega)
  · apply light_cone
    intro m f _
    exact agrees h m (by omega)

def exampleInput : Plan := fun i => decide (i=2 ∨ i=4)

theorem examplePulse {x : Row} (h : Contains x exampleInput 5) :
    run x 50 (-28)=false ∧ run x 57 (-28)=true ∧
      run (pulse (run x 50) (-28)) 7 (-28)=false := by
  have a := finiteFirst (k:=1) h (by decide)
  have b := finiteSecond (k:=0) h (by decide)
  have c := finiteResponse (k:=0) h (by decide)
  dsimp only at c
  rw [b] at c
  exact ⟨a.trans (by decide +kernel),b.trans (by decide +kernel),c.trans (by decide +kernel)⟩

end Rule30.ForwardLoom.Braid.Duplex
