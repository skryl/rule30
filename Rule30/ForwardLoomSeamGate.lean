import Rule30.ForwardLoomSeamTable

/-! The vacant command costs exactly as many physical ticks as a
populated one. The left rail differs in the first temporal bit. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def returned (x : Row) := [x 0,x 1,x 2,x 3]
def flag (x : Row) := [x 3,x 4]
def Sent (x : Row) (t : Nat) := Watched.Control.First x t ∧ flag (run x t)=[true,true]

theorem Sent.prepend {x y : Row} {n t : Nat} (g : Gap x n y) (h : Sent y t) :
    Sent x (n+t) := ⟨g.completes h.1,by rw [run_add,g.eq,h.2]⟩

theorem bank_data {x : Nat} {q : Bool} (h : Holds x q) (cs : Word) :
    cell cs x 1=false ∧ cell cs x 2=q ∧ cell cs x 3=(!q) := by
  have a := h.bits
  exact a

variable {x : Nat} {q : Bool} (h : Holds x q) (cs : Word)

include h

theorem toggle :
    ∃y,Holds y (!q) ∧ ∀cs : Word,Gap (cell (op 3++cs) x) 4 (cell cs y) := by
  obtain ⟨e,l,u,v⟩ := toggles q
  have r := uniform h (change q) e
  rw [l,u,v] at r
  exact r

theorem suspend :
    ∃y,Holds y q ∧ ∀cs : Word,Gap (cell (frame false++cs) x) 16 (cell cs y) := by
  obtain ⟨_,h₁,e₁⟩ := toggle h
  obtain ⟨_,h₂,e₂⟩ := toggle h₁
  obtain ⟨_,h₃,e₃⟩ := toggle h₂
  obtain ⟨d,h₄,e₄⟩ := toggle h₃
  simp only [Bool.not_not] at h₄
  refine ⟨d,h₄,fun cs => ?_⟩
  exact (e₁ _).trans ((e₂ _).trans ((e₃ _).trans (e₄ cs)))

theorem invert :
    ∃y,Holds y (!q) ∧ Gap (cell (op 3++cs) x) 4 (cell cs y) := by
  obtain ⟨y,g,r⟩ := toggle h
  exact ⟨y,g,r cs⟩

theorem idle :
    ∃y,Holds y q ∧ Gap (cell (frame false++cs) x) 16 (cell cs y) := by
  obtain ⟨y,g,r⟩ := suspend h
  exact ⟨y,g,r cs⟩

omit h
theorem lowBit (x : Nat) (s : Word) :
    cell s x 0=(tape s) 0 := rfl

theorem enabled (a : Holds x true) (l : tape cs 0=false) :
    ∃y,Holds y false ∧ Stable y ∧
      Gap (cell (frame true++cs) x) 16 (cell cs y) ∧ returned (cell cs y)=loop := by
  obtain ⟨e,u,v⟩ := checks true
  have r := uniform a _ e
  rw [u,v] at r
  obtain ⟨y,h,k⟩ := r
  have g := k cs
  obtain ⟨f,m⟩ := accepted h
  obtain ⟨j,q,d⟩ := bank_data f cs
  exact ⟨y,f,m,g,by rw [returned,lowBit,l,j,q,d];rfl⟩

theorem trigger (a : Holds x false) (l : tape cs 0=false) :
    Sent (cell (frame true++cs) x) 16 := by
  obtain ⟨e,u,v⟩ := checks false
  have r := uniform a _ e
  rw [u,v] at r
  obtain ⟨y,h,k⟩ := r
  have g := k cs
  obtain ⟨b,_,c,d⟩ := fired h
  constructor
  · apply g.report
    rw [alarm_iff,lowBit,l]
    exact ⟨rfl,b⟩
  rw [g.eq]
  change [y.testBit 2,y.testBit 3]=_
  rw [c,d]

end Rule30.ForwardLoom.Seam
