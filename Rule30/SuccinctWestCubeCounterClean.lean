import Rule30.SuccinctWestCubeCounterBeat

/-! On the whole half-line that drives all future observations of
the register, the clock output is the unique site distinguishing the
two commands. This gives a sufficient condition on a row of an orbit,
without modifying that orbit or looking at any earlier row. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six
set_option Elab.async false
set_option maxHeartbeats 4400000
attribute [local irreducible] Rule30.run

def raw (o : Int) (up q : Bool) (b : Fin 4) : Row := fun i =>
  if i<o then (pack (select up) b).val.testBit (o-1-i).toNat
  else if i<o+23 then (Four.edge false true false q).testBit (i-o).toNat
  else pattern 4 (5-o) i

theorem launch (o : Int) (up q : Bool) (b : Fin 4) :
    Register (raw o up q b) o up q b := by
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [raw,if_pos (by omega),show (o-1-(o-1-↑i)).toNat=i by omega]
  · intro i l
    rw [raw,if_neg (by omega),if_pos (by omega),show (o+↑i-o).toNat=i by omega]
  intro i
  rw [raw,if_neg (by omega),if_neg (by omega),Transport.supply,pattern,pattern,
    show 5-o+(o+↑(23:Nat)+↑i)=3+↑(25:Nat)+↑i by omega]

variable {x y : Row} {o : Int} {up q r : Bool} {b : Fin 4}

theorem outside (h : Register x o up q b) (g : Register y o up r b)
    (i : Int) (l : o<i) : x i=y i := by
  by_cases a : o+23≤i
  · rw [Transport.east h.2 i a,Transport.east g.2 i a]
  have z : ∀q r,∀j : Fin 22,(Four.edge false true false q).testBit (j.val+1)=
      (Four.edge false true false r).testBit (j.val+1) := by decide +kernel
  let j : Fin 22 := ⟨(i-o-1).toNat,by omega⟩
  have u : o+↑(j.val+1:Nat)=i := by unfold j;dsimp;omega
  rw [←u,h.2.1 _ (by omega),g.2.1 _ (by omega)]
  exact z q r j

theorem clean (h : Register x o up q b) (g : Register y o up r b)
    (i : Int) (l : o-6+30611≤i) (e : i≠o+30611) :
    run x 30611 i=run y 30611 i := by
  by_cases a : o+30611<i
  · exact light_cone fun j c _ => outside h g j (by omega)
  rw [show i=o-6+30611+↑(i-(o-6+30611)).toNat by omega,
    side h _ (by omega),side g _ (by omega)]

theorem same (h : Register x o up q b) (g : ∀i : Int,o-6≤i → y i=x i) :
    Register y o up q b := by
  exact ⟨fun i l => (g _ (by omega)).trans (h.1 i l),
    fun i l => (g _ (by omega)).trans (h.2.1 i l),fun i => (g _ (by omega)).trans (h.2.2 i)⟩

def Wired (y : Row) (o : Int) (up : Bool) (b : Fin 4) :=
  ∀i : Int,o-6+30611≤i → i≠o+30611 → y i=run (raw o up false b) 30611 i

theorem feeds (h : Register x o up q b) : Wired (run x 30611) o up b :=
  clean h (launch o up false b)

theorem control (h : Wired y o up b) (n : Nat) (l : 1≤n) :
    Register (run y (548864*n-30611)) (o+↑(548864*n:Nat)) up (y (o+30611))
      (add b (amount up (y (o+30611))*n)) := by
  let g := launch o up (y (o+30611)) b
  have a (i : Int) (u : o-6+30611≤i) :
      y i=run (raw o up (y (o+30611)) b) 30611 i := by
    by_cases e : i=o+30611
    · rw [e,output g]
    exact (h _ u e).trans ((feeds g _ u e).symm)
  apply same (motion g n)
  intro i j
  conv => rhs;arg 2;rw [show 548864*n=30611+(548864*n-30611) by omega]
  rw [run_add]
  exact light_cone fun k c _ => a k (by omega)

end Rule30.Succinct.West.Wave.Cube.Counter.Six
