import Rule30.SuccinctWestCubeBankPins

/-! A change to the target cannot affect even one cell strictly east
of its ray. The controls can be transported with either target value
for all time. Both runs may have arbitrary, unrelated western tails. -/
namespace Rule30.Succinct.West.Wave.Cube.Four.Bank
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local irreducible] Rule30.run

variable {x y : Row} {k : Nat} {u v e q r : Bool}

theorem edgeBit (h : Ready x k u v e q) : x (left k-7)=(!q) := by
  have t : ∀u v e q,(seed u v e q).testBit 3=(!q) := by decide +kernel
  rw [show left k-7=left k-10+↑(3:Nat) by omega,h.1 _ (by decide),t]

theorem sameEast (h : Ready x k u v e q) (b : Ready y k u v e r)
    (i : Int) (l : left k-7<i) : y i=x i := by
  by_cases a : left k+16≤i
  · rw [Transport.east b i (by omega),Transport.east h i (by omega)]
  have t : ∀u v e q r,∀j : Fin 22,
      (seed u v e q).testBit (4+j.val)=(seed u v e r).testBit (4+j.val) := by decide +kernel
  let j : Fin 22 := ⟨(i-(left k-6)).toNat,by omega⟩
  have z : left k-10+↑(4+j.val:Nat)=i := by unfold j;dsimp;omega
  rw [←z,h.1 _ (by omega),b.1 _ (by omega),t _ _ _ r q j]

def front (k t : Nat) : Int := left k-7+↑t

theorem independent (h : Ready x k u v e q) (b : Ready y k u v e r) (t : Nat) :
    run y t (front k t)=(r ^^ q ^^ run x t (front k t)) ∧
    ∀i : Int,front k t<i → run y t i=run x t i := by
  constructor
  · have a := xorTip t (fun i l _ => sameEast h b i l)
    rw [edgeBit b,edgeBit h] at a
    unfold front
    rw [a]
    cases r <;> cases q <;> rfl
  intro i l
  exact light_cone fun j p _ => sameEast h b j (by unfold front at l;omega)

theorem free (k m : Nat) (u v e : Bool) :
    let launchAt := fun q => board (8*k) u v e q
    let t := date (8*k)+12+(137216*m+440)
    (∀s : Bool,∃q : Bool,
      Pins (launchAt q) k m 440 u v e s ∧
      Pins (launchAt q) k m 490 u v e (s ^^ v) ∧
      Pins (launchAt q) k m 734 u v e (s ^^ v ^^ (u && v))) ∧
    (∀i : Int,5+↑(137216*m+440:Nat)<i →
      run (launchAt false) t i=run (launchAt true) t i) := by
  constructor
  · intro s
    let q := s ^^ output 0xc6 u v e
    have a := (register (launch (8*k) u v e q) m).2.2
    have z : laterBit u v e q=s := by simp [laterBit,q,Bool.xor_assoc]
    rw [z] at a
    exact ⟨q,a⟩
  intro i l
  exact (independent (launch (8*k) u v e true) (launch (8*k) u v e false) _).2 i
    (by unfold front left;omega)

end Rule30.Succinct.West.Wave.Cube.Four.Bank
