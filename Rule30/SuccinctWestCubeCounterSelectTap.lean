import Rule30.SuccinctWestCubeCounterSelectWrite

/-! A fixed three-tap receiver. Taps 24 and 91 differ by exactly
one spatial period of the eastern background. They agree until
the moving packet reaches that part of the receiver. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six.Selector
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 16000
attribute [local irreducible] Rule30.run

def mark (x : Row) := x 0=false ∧ x 24=false ∧ x 91=true
def firstAt (x : Row) (t : Nat) := mark (run x t) ∧ ∀s,s<t → ¬mark (run x s)

variable {x : Row} {p : Int} {k : Nat} {up q c r : Bool}

theorem equal (h : Triple.Ready x p up q c) (t : Nat) :
    ∀i : Int,p+35+↑t≤i → run x t i=run x t (i+67) := by
  induction t with
  | zero =>
    intro i l
    rw [Rule30.run,Transport.east h i (by omega),Transport.east h (i+67) (by omega)]
    let a : Int := 3+↑(25:Nat)-(p+↑(35:Nat))
    change Barrier.blue.testBit (((a+i)%67).toNat)=Barrier.blue.testBit (((a+(i+67))%67).toNat)
    rw [show (a+i)%67=(a+(i+67))%67 by omega]
  | succ t ih =>
    intro i l
    rw [Rule30.run,Rule30.step,Rule30.step,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega),
      show i-1+67=i+67-1 by omega,show i+1+67=i+67+1 by omega]

theorem prior (h : Triple.Ready x p up q c) (t : Nat) (l : p+35+↑t≤24) :
    ¬mark (run x t) := by
  rintro ⟨_,a,b⟩
  have z : run x t 24=run x t 91 := equal h t 24 l
  rw [a,b] at z
  contradiction

def bit (up q c : Bool) (j i : Nat) :=
  (evolve (Triple.near up q c) (24+j)).testBit (11+i-j)

theorem probe (h : Triple.Ready x (-90957) up q c) (j i : Nat) (l : j≤12)
    (a : j≤11+i) (b : i≤91) :
    run x (90946+j) ↑i=bit up q c j i := by
  rw [bit,Triple.near,←Dock.evolve_add,
    ←Transport.probe (Triple.move h) (by decide) _ _ (by omega),
    ←run_add,show 90584+(338+(24+j))=90946+j by omega,
    show -90957+90584+↑(338+(24+j):Nat)+↑(11+i-j:Nat)=↑i by omega]

theorem early : ∀up q c,∀j : Fin 10,¬(bit up q c j.val 0=false ∧
    bit up q c j.val 24=false ∧ bit up q c j.val 91=true) := by decide +kernel

theorem later : ∀up q c,
    let j := if up && q then 11 else 10
    (bit up q c j 24=false ∧ bit up q c j 91=true) ∧
    ((up && q)=true → bit up q c 12 24=false ∧ bit up q c 12 91=true) := by
  decide +kernel

theorem quiet (h : Triple.Ready x (Triple.left k) up q c) (t : Nat)
    (l : t<Triple.date k) : ¬mark (run x t) := by
  by_cases a : t<140509184*k+90946
  · exact prior h t (by unfold Triple.left Triple.date;omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  have b := Triple.arrive h
  have u : j<10 := by unfold Triple.date at l;omega
  rw [Nat.add_assoc,run_add]
  rintro ⟨f,g,d⟩
  exact early up q c ⟨j,u⟩ ⟨(probe b j 0 (by omega) (by omega) (by decide)).symm.trans f,
    (probe b j 24 (by omega) (by omega) (by decide)).symm.trans g,
    (probe b j 91 (by omega) (by omega) (by decide)).symm.trans d⟩

theorem gate (h : Triple.Ready x (Triple.left k) up q c) (n : Nat) (l : n≤2)
    (b : (up && q)=false → n=0) (d : (up && q)=true → 1≤n) :
    mark (run x (Triple.date k+n)) ↔ run x (Triple.date k+n) 0=false := by
  refine ⟨fun m => m.1,fun z => ⟨z,?_⟩⟩
  have w := Triple.arrive h
  have u : bit up q c (10+n) 24=false ∧ bit up q c (10+n) 91=true := by
    obtain ⟨g,v⟩ := later up q c
    by_cases a : (up && q)=true
    · rw [if_pos a] at g
      rcases (show n=1 ∨ n=2 by have := d a;omega) with rfl|rfl
      · exact g
      exact v a
    rw [if_neg a] at g
    rw [b (Bool.eq_false_iff.mpr a)]
    exact g
  rw [show Triple.date k+n=140509184*k+(90946+(10+n)) by unfold Triple.date;omega,run_add]
  exact ⟨(probe w _ 24 (by omega) (by omega) (by decide)).trans u.1,
    (probe w _ 91 (by omega) (by omega) (by decide)).trans u.2⟩

end Rule30.Succinct.West.Wave.Cube.Counter.Six.Selector
