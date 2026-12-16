import Rule30.HiddenTileHollySixteenTenTagQuadScript

/-! A request starts with both counter bits on the same row.
The active values use unary queue lengths one through four. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Quad.Stream

abbrev Value := Fin 4
def code (v : Value) : Active := ⟨v.val+2,by omega⟩

theorem unary (v : Value) : tape (code v)=List.replicate (v.val+1) true := by decide +revert +kernel

theorem reads {x : Row} {f : Feed} {r : Active} {v : Value} {n : Nat}
    (g : Present x (supply f 0) (record r)) (h : state f r n=code v) :
    run x (period*(5*n)) 5=v.val.testBit 1 ∧ run x (period*(5*n)) 7=v.val.testBit 0 := by
  have z := running g (5*n)
  rw [position,show 5*n/5=n by omega,show 5*n%5=0 by omega,h,stage] at z
  have u : ∀a : Value,7<Sixteen.span (key (record (code a))) ∧
      (Sixteen.code (key (record (code a)))).testBit 5=a.val.testBit 1 ∧
      (Sixteen.code (key (record (code a)))).testBit 7=a.val.testBit 0 := by decide +kernel
  obtain ⟨l,b,c⟩ := u v
  exact ⟨(z.word 5 (by omega)).symm.trans b,(z.word 7 l).symm.trans c⟩

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Quad.Stream
