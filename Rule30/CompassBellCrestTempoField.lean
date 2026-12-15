import Rule30.CompassBellCrestTempoGateLoop

/-! A western period of 67 restores a nine-cell packet every eight
ticks. All cells at or east of the input site are unconstrained. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field
open Turn (Present path pathStep)

def packet : Nat := 282
def stamp : Nat := 0x46a3a9e2150ccaa5e8d4753c42a19
def bank (v : Nat) := (117,2^115*v+stamp)

theorem shape : stamp<2^115 ∧ stamp%2^16=(stamp >>> 67)%2^16 ∧
    stamp >>> 106=packet := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem checked : ∀v : Fin 4,
    106≤(path (bank v.val) 8).1 ∧
    (path (bank v.val) 8).2%2^106=stamp >>> 9 := by decide +kernel

def West (x : Row) (j : Int) :=
  Strip x (j-115) 115 stamp ∧ ∀i<j-32,x (i-67)=x i

variable {x : Row} {j : Int}

theorem overlap (i : Nat) (hi : i<16) :
    stamp.testBit i=stamp.testBit (67+i) := by
  have g := congrArg (fun v : Nat => v.testBit i) shape.2.1
  simpa only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true hi,
    Bool.true_and] using g

theorem West.back (p : West x j) (t : Nat) (i : Int) (hi : i+↑t<j-32) :
    run x t (i-67)=run x t i := by
  induction t generalizing i with
  | zero => exact p.2 _ (by omega)
  | succ t ih =>
    rw [run,step,step,show i-67-1=i-1-67 by omega,show i-67+1=i+1-67 by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem West.last (p : West x j) : Strip x (j-9) 9 packet := by
  intro i hi
  rw [←shape.2.2,Nat.testBit_shiftRight,show j-9+↑i=j-115+↑(106+i) by omega]
  exact p.1 _ (by omega)

theorem West.core (p : West x j) :
    Strip (run x 8) (j-107) 106 (stamp >>> 9) := by
  obtain ⟨v,l,w⟩ := Restart.packed x j 2
  have z : Present x (j-115) 0 (bank v) := by
    rw [Present,Ruler.origin]
    exact Pace.join (l:=115) p.1 w shape.1
  have g := pathStep z 8
  rw [Present] at g
  have h := g.trim (checked ⟨v,l⟩).1 (checked ⟨v,l⟩).2
  intro i hi
  have r := h i hi
  rwa [Ruler.frame,show j-115+↑i+↑(8:Nat)=j-107+↑i by omega] at r

theorem West.window (p : West x j) :
    Strip (run x 8) (j-1-115) 115 stamp := by
  intro i hi
  by_cases e : i<9
  · have f := p.back 8 (j-1-115+↑i+67) (by omega)
    rw [Int.add_sub_cancel] at f
    have h := p.core (58+i) (by omega)
    rw [Nat.testBit_shiftRight,show 9+(58+i)=67+i by omega] at h
    rw [f,overlap _ (by omega),show j-1-115+↑i+67=j-107+↑(58+i) by omega,h]
  have h := p.core (i-9) (by omega)
  rw [Nat.testBit_shiftRight,show 9+(i-9)=i by omega,
    show j-107+↑(i-9)=j-1-115+↑i by omega] at h
  exact h

theorem West.next (p : West x j) :
    West (run x 8) (j-1) := by
  refine ⟨p.window,?_⟩
  intro i hi
  by_cases e : i+8<j-32
  · exact p.back _ _ e
  let k := (i-j+49).toNat
  have h := (p.window k (by unfold k;omega)).trans (overlap k (by unfold k;omega))
  have f := p.window (67+k) (by unfold k;omega)
  rw [show j-1-115+↑k=i-67 by unfold k;omega] at h
  rw [show j-1-115+↑(67+k)=i by unfold k;omega] at f
  exact h.trans f.symm

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field
