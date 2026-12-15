import Rule30.DoubleLiveRouteGrid
import Rule30.DoubleLiveRouteWrite

/-!
A live edit of one program bit, followed by ordinary unedited returns.
The observer uses the original pulses before the edit and physical
outputs on the edited orbit afterwards. If the new word encodes a
legal instruction then it selects the corresponding full successor.
Every later return uses the original table.
-/
namespace Rule30.Two.Grid
open Ray (Label Table State)
open Double.Live

def patch (z : Row) (k : Nat) (v : Bool) :=
  Route.write (run z (64*k+58)) v

def editedSignal (z w : Row) (k i : Nat) :=
  if i<k then signal z i else run w (64*i+61-(64*k+58)) 1

def editedLag (m h : Nat) (z w : Row) (k : Nat) :=
  let label := number (fun i => editedSignal z w k (4+i)) (bits m)
  let words := fun d => number (fun i => editedSignal z w k (lane m d i)) (bits m)
  64*(span m*delta m h label (select words))

def redirect (m h : Nat) (z : Row) (k : Nat) (v : Bool) :=
  let w := patch z k v
  run w (editedLag m h z w k-(64*k+58))

variable {m h t x y k : Nat} {s : State m} {z : Row} {p : Table m}

private theorem change {b c : Train} (g : Fits z b c) (k : Nat) (v : Bool) :
    let d := fun i => if i=k then v else b i
    ∃ z', Fits z' d c ∧ patch z k v=run z' (64*k+58) ∧
      editedSignal z (patch z k v) k=signal z' := by
  let d := fun i => if i=k then v else b i
  let w : Row := fun j => if j≤0 then seed d c 0 j else z j
  have f : Fits w d c := by
    intro j
    rw [show w (-↑j)=seed d c 0 (-↑j) by simp [w]]
    exact fits_seed _ _ _ _
  have e : patch z k v=run w (64*k+58) := by
    have r := Route.write_eq g f (fun j l => by simp [w,show ¬j≤0 by omega])
      (n:=k) (fun i l => by simp [d,l])
    simpa only [patch,d,if_true] using r
  refine ⟨w,f,e,?_⟩
  funext i
  rw [editedSignal]
  split
  · rename_i l
    rw [signal,signal,(g.compare i).1,(f.compare i).1,show d i=b i from if_neg (by omega)]
  rw [e,← run_add,Nat.add_sub_of_le (by omega),signal]

private theorem lag_eq {v : Bool} {w : Row}
    (e : editedSignal z (patch z k v) k=signal w) :
    editedLag m h z (patch z k v) k=lag m h w := by
  rw [editedLag,e];rfl

/-- A single live write to site one implements any one-bit change
of this instruction. The proof makes no change elsewhere in the row
and requires no further writes on any continuation. -/
theorem Position.patch (a : Position p h x y t s z) (l : t<h)
    (op : Instr (Label m)) (b : k<span m)
    (e : ∀ i<span m, i≠k → program s.pc (p s.pc) i=program s.pc op i) :
    let v := program s.pc op k
    let w := Grid.patch z k v
    radius m≤editedLag m h z w k ∧
    Position p h x y (t+1) (step (fun _ => op) s) (redirect m h z k v) := by
  let v := program s.pc op k
  let p' : Table m := fun _ => op
  obtain ⟨i,j,c,g⟩ := a
  let u := span m*address h t i j s.pc
  let b₀ := drop (first p h) u
  let c₀ := drop (second m h x y) u
  let d := fun r => if r=k then v else b₀ r
  obtain ⟨w,f,eq,r⟩ := change (show Fits z b₀ c₀ from g) k v
  change Fits w d c₀ at f
  have o : Packet s.pc op (decide (0<s.x)) (decide (0<s.y)) w := by
    have r₁ := c.xValue
    have r₂ := c.yValue
    obtain ⟨u₁,u₂⟩ := c.cap (Nat.le_of_lt l)
    refine ⟨d,c₀,f,?_⟩
    intro t' g'
    have io := fields p x y s.pc (Nat.le_of_lt l) u₁ u₂ g'
    rw [show decide (0<s.x)=decide (h<x+i) by rw [decide_eq_decide];omega,
      show decide (0<s.y)=decide (h<y+j) by rw [decide_eq_decide];omega]
    refine ⟨?_,io.2⟩
    by_cases h' : t'=k
    · subst t';exact if_pos rfl
    exact (if_neg h' : d t'=b₀ t').trans (io.1.trans (e _ g' h'))
  obtain ⟨w₁,w₂⟩ := c.offset l p'
  let dist := delta m h s.pc.val (exit p' s)
  have hi : span m≤span m*dist := Nat.le_mul_of_pos_right _ w₁
  have len : editedLag m h z (Grid.patch z k v) k=64*(span m*dist) := by
    rw [lag_eq r,lag,o.pc,o.choice];rfl
  refine ⟨Nat.le_trans (Nat.mul_le_mul_left 64 hi) (Nat.le_of_eq len.symm),_,_,(c.next l p').1,?_⟩
  have tail : drop d (span m*dist)=drop b₀ (span m*dist) := by
    funext i
    rw [drop,drop,show d (span m*dist+i)=b₀ (span m*dist+i) from if_neg (by omega)]
  have fit := Fits.after f (span m*dist)
  rw [tail] at fit
  dsimp only [b₀,c₀,u] at fit
  rw [drop_add,drop_add,← Nat.mul_add,show address h t i j s.pc+dist=_ from w₂] at fit
  change Aligned _ _ _ _ _ _ _ _ (redirect m h z k v)
  rw [redirect,len,eq,← run_add,Nat.add_sub_of_le (by omega)]
  exact fit

theorem Packet.edit {q : Label m} {op : Instr (Label m)} {u w : Bool}
    (g : Packet q op u w z) (l : k<span m) (v : Bool) :
    run z (64*k+58) 1=program q op k ∧
    run (patch z k v) 3 1=(v && operands m u w k) := by
  obtain ⟨b,c,f,h⟩ := g
  obtain ⟨r,a,e,_⟩ := change f k v
  rw [Route.first f,e,← run_add,show 64*k+58+3=64*k+61 by omega,(a.compare k).1]
  exact ⟨(h _ l).1,by simp [(h _ l).2]⟩

namespace Fork

/-- Normal control increments X forever. Label two instead
decrements X and transfers to the halt on label one. -/
def table : Table 2 := fun q =>
  if q.val=0 then .incX 0 else if q.val=2 then .decX 1 1 else .halt

def start (y : Nat) : State 2 := ⟨0,0,y⟩

theorem width : bits 2=2 := by
  have a : 1≤Nat.log2 3 := (Nat.le_log2 (by decide)).mpr (by decide)
  have b : Nat.log2 3<2 := (Nat.log2_lt (by decide)).mpr (by decide)
  change Nat.log2 3+1=2;omega

theorem index : 7<span 2 := by rw [span,width];decide

theorem single (i : Nat) (l : i<span 2) (e : i≠7) :
    program 0 (table 0) i=program (m:=2) 0 (.incX 2) i := by
  have f : ∀ j : Fin (span 2), j.val≠7 →
      program 0 (table 0) j.val=program (m:=2) 0 (.incX 2) j.val := by
    rw [span,width]
    simp only [program,width]
    decide
  exact f ⟨i,l⟩ e

/-- In any installation with room for two instructions, one physical
bit selects a different later instruction. That instruction changes
X's zero test and the sampled halt. The rest of the table is intact. -/
theorem steering (h : Nat) (l : 2≤h) (y : Nat) :
    let z := view table h (start y) 0
    let a := jump 2 h (jump 2 h z)
    let b := jump 2 h (redirect 2 h z 7 true)
    run z 506 1=false ∧ run z 509 1=false ∧ run (patch z 7 true) 3 1=true ∧
      Position table h 0 y 2 ⟨0,2,y⟩ a ∧ Position table h 0 y 2 ⟨1,0,y⟩ b ∧
      a (-59)=true ∧ b (-59)=false ∧
      ¬Halve.alarm.fires (run a 187) ∧ Halve.alarm.fires (run b 187) := by
  let z := view table h (start y) 0
  have g : Position table h 0 y 0 (start y) z := reached table h (start y) (Nat.zero_le _)
  have r := g.packet (Nat.zero_le _)
  have u := r.edit index true
  have f := r.signal index
  have v₀ := (g.patch (by omega) (.incX 2) index single).2
  have h₀ : program 0 (table 0) 7=false := by rw [program,width];decide
  have h₁ : program (m:=2) 0 (.incX 2) 7=true := by rw [program,width];decide
  have hv (a b : Bool) : operands 2 a b 7=true := by
    cases a <;> cases b <;> rw [operands,width] <;> decide
  simp only [start,h₀,h₁,hv,Bool.false_and,Bool.true_and] at u f v₀
  have v : Position table h 0 y 1 ⟨2,1,y⟩ (redirect 2 h z 7 true) := v₀
  have a : Position table h 0 y 2 ⟨0,2,y⟩ (jump 2 h (jump 2 h z)) :=
    ((g.advance (by omega)).2.advance (by omega)).2
  have b : Position table h 0 y 2 ⟨1,0,y⟩ (jump 2 h (redirect 2 h z 7 true)) :=
    (v.advance (by omega)).2
  have p := a.packet l
  have q := b.packet l
  have e : table 0≠.halt := by decide
  exact ⟨u.1,f,u.2,a,b,p.tests.1,q.tests.1,fun h => e (p.halt.mp h),
    q.halt.mpr (by change table 1=.halt;decide)⟩

end Fork

end Rule30.Two.Grid
