import Rule30.CompassBellCrestTempoStock

namespace Rule30.HiddenTile.Difference.Pivot.Tempo
open Turn (Present path pathStep)

inductive Phase where
  | start (slow : Bool)
  | signal (slow : Bool)
  | coast (slow : Bool)
  | wait
  deriving DecidableEq, Repr

def Phase.word : Phase → Nat
  | .start b => if b then 892 else 636
  | .signal b => if b then 31 else 671
  | .coast b => if b then 622 else 958
  | .wait => 318

def Phase.step : Phase → Phase
  | .start b => .signal b
  | .signal b => .coast b
  | .coast b => if b then .wait else .start false
  | .wait => .start true

def Phase.prompt : Phase → Bool
  | .start _ => true
  | _ => false

def Active (x : Row) (j : Int) (q : Phase) := West x j ∧ Strip x j 10 q.word

def bank14 (q : Phase) (v : Nat) := (33,2^19*(2^10*v+q.word)+packet)

set_option maxHeartbeats 9000000 in
theorem advance (q : Phase) : q.word<2^10 ∧
    ∀v : Fin 16, let f := path (bank14 q v.val) 13
        10≤f.1 ∧ f.2 % 2^10=q.step.word := by
  cases q <;> (try rename_i b;cases b) <;> decide +kernel

variable {x : Row} {j : Int} {q : Phase} {s : Bool}

theorem Active.next (p : Active x j q) : Active (run x 13) (j-6) q.step := by
  refine ⟨p.1.next,?_⟩
  obtain ⟨v,l,w⟩ := Restart.packed x (j+10) 4
  have r : Strip x (j+10-↑(10:Nat)) 10 q.word := by
    rw [show j+10-↑(10:Nat)=j by omega];exact p.2
  have h := Pace.join r w (advance q).1
  rw [show j+10-↑(10:Nat)=j by omega] at h
  have z : Present x (j-19) 0 (bank14 q v) := by
    rw [Present,Ruler.origin]
    exact Pace.join (l:=19) p.1.last h (by decide)
  have g := pathStep z 13
  rw [Present] at g
  obtain ⟨a,b⟩ := (advance q).2 ⟨v,l⟩
  have u := g.trim (m:=10) (q:=q.step.word) a b
  intro i hi
  have f := u i hi
  rwa [Ruler.frame,show j-19+↑i+↑(13:Nat)=j-6+↑i by omega] at f

theorem bit (p : Active x j (.start s)) : x (j+8)=s :=
  (p.2 8 (by decide)).trans (by cases s <;> rfl)

theorem switch (p : Active x j (.start s)) :
    Active (Five.Stock.flip x (j+8)) j (.start (!s)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    rw [Five.Stock.flip,if_neg (by omega),p.1.1 i hi]
  · intro i hi
    rw [Five.Stock.flip,Five.Stock.flip,if_neg (by omega),if_neg (by omega),p.1.2 _ hi]
  intro i hi
  rw [Five.Stock.flip,p.2 i hi]
  simp only [show (j+↑i=j+8)=(i=8) by apply propext;omega]
  have f : ∀i : Fin 10,(if i.val=8 then !(Phase.start s).word.testBit i.val
      else (Phase.start s).word.testBit i.val)=(Phase.start (!s)).word.testBit i.val := by
    cases s <;> decide
  exact f ⟨i,hi⟩

end Rule30.HiddenTile.Difference.Pivot.Tempo
