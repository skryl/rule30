import Rule30.CompassBellCrestTempoFieldWrite

/-! A single generated pulse writes the next control. Toggling that
pulse changes only the control on the following row. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field
open Turn (Present path pathStep)


def Valid (x : Row) (j : Int) := Run x j ∧ ¬Strip x j 4 8
def block (v : Nat) := (18,2^9*v+packet)

set_option maxHeartbeats 14000000 in
theorem checkValid : ∀v : Fin 512,
    let y := path (block v.val) 8
    y.2%2^(min 4 y.1)≠8%2^(min 4 y.1) := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem checkPulse : ∀v : Fin 128,
    let y := path (input v.val) 7
    y.2.testBit 0=true ∧
      (v.val%16≠8 → y.2.testBit 2=true) ∧ 3≤y.1 := by decide +kernel

variable {x : Row} {j : Int}

theorem West.valid (p : West x j) : Valid (run x 8) (j-1) := by
  refine ⟨p.restored,?_⟩
  obtain ⟨v,l,w⟩ := Restart.packed x j 9
  have z : Present x (j-9) 0 (block v) := by
    rw [Present,Ruler.origin]
    exact Pace.join (l:=9) p.last w (by decide)
  have g := pathStep z 8
  rw [Present] at g
  intro f
  apply checkValid ⟨v,l⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases a : i<min 4 (path (block v) 8).1
  · have b := g i (by omega)
    rw [Ruler.frame,show j-9+↑i+↑(8:Nat)=j-1+↑i by omega,f i (by omega)] at b
    rw [←b]
  simp only [decide_eq_false a,Bool.false_and]

theorem Valid.flanks (p : Valid x j) : run x 7 (j-2)=true ∧ run x 7 j=true := by
  obtain ⟨v,l,w⟩ := Restart.packed x j 7
  have g := p.1.1.track w 7
  rw [Present] at g
  obtain ⟨a,b,c⟩ := checkPulse ⟨v,l⟩
  have f := (g 0 (Nat.lt_of_lt_of_le (by decide : 0<3) c)).trans a
  have h := (g 2 c).trans (b (fun e => p.2 (w.trim (m:=4) (by decide) e)))
  rw [Ruler.frame,show j-9+↑(0:Nat)+↑(7:Nat)=j-2 by omega] at f
  rw [Ruler.frame,show j-9+↑(2:Nat)+↑(7:Nat)=j by omega] at h
  exact ⟨f,h⟩

theorem Valid.pulse (p : Valid x j) : run x 7 (j-1)=(!write x j) := by
  rw [←p.1.1.writes p.1.2,show run x 8=step (run x 7) by rfl,step,p.flanks.2,localRule]
  cases run x 7 (j-1) <;> rfl

theorem isolated (a : x (j-2)=true) (b : x j=true) : step (Five.Stock.flip x (j-1))=Five.Stock.flip (step x) j := by
  funext i
  by_cases c : i=j
  · subst i
    rw [Five.Stock.flip,if_pos rfl,step,step,Five.Stock.flip,Five.Stock.flip,Five.Stock.flip,if_pos rfl,if_neg (by omega),if_neg (by omega),
      b,localRule,localRule]
    cases x (j-1) <;> rfl
  by_cases d : i=j-1
  · subst i
    rw [Five.Stock.flip,if_neg c,step,step,Five.Stock.flip,Five.Stock.flip,Five.Stock.flip,if_neg (by omega),if_pos rfl,
      if_neg (by omega),Int.sub_add_cancel,b,localRule,localRule]
    simp
  by_cases e : i=j-2
  · subst i
    rw [Five.Stock.flip,if_neg c,step,step,Five.Stock.flip,Five.Stock.flip,Five.Stock.flip,if_neg (by omega),if_neg (by omega),
      if_pos (by omega),a,localRule,localRule]
    simp
  rw [Five.Stock.flip,if_neg c,step,step,Five.Stock.flip,Five.Stock.flip,Five.Stock.flip,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem Valid.only (p : Valid x j) :
    step (Five.Stock.flip (run x 7) (j-1))=Five.Stock.flip (run x 8) j := isolated p.flanks.1 p.flanks.2

theorem Run.edit (p : Run x j) : Run (Five.Stock.flip x (j+1)) j := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    rw [Five.Stock.flip,if_neg (by omega),p.1.1 _ hi]
  · intro i hi
    rw [Five.Stock.flip,Five.Stock.flip,if_neg (by omega),if_neg (by omega),p.1.2 _ hi]
  rw [Five.Stock.flip,if_neg (by omega),p.2]

theorem Valid.continues (p : Valid x j) :
    Run (step (Five.Stock.flip (run x 7) (j-1))) (j-1) := by
  rw [p.only]
  have g := p.1.1.restored.edit
  rwa [Int.sub_add_cancel] at g

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field
