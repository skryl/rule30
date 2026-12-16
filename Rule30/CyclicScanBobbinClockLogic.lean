import Rule30.CyclicScanBobbinClockCut
import Rule30.CyclicScanBobbinCircuitContact

/-! A generated Boolean at literal site 64 controls the permanent active orbit versus extinction. The rest of the generated queue is identical for every assignment. Toggling only that position reverses the exhaustion verdict. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clock42
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

open Circuit (Formula Program constants evaluate launch literal)
variable {ι : Type}

def control (g : Formula ι) : Program ι :=
  constants [false,false,false,false] ++ [g] ++ constants remainder

theorem controlled (σ : ι → Bool) (g : Formula ι) :
    evaluate σ (control g)=contact (g.value σ) := by
  rw [control,evaluate,List.map_append,List.map_append,←evaluate,←evaluate,←evaluate,
    Circuit.unroll,Circuit.unroll]
  rfl

theorem lit (σ : ι → Bool) (g : Formula ι) :
    line source (Circuit.seed σ (control g)) (launch σ (control g))=
      literal (contact (g.value σ)) := by
  rw [Circuit.written,controlled]

theorem active (σ : ι → Bool) (g : Formula ι) (a : g.value σ=true) (m : Nat) (i : Step) :
    let gs := control g
    let w := Circuit.seed σ gs
    read w (stamp w (Circuit.rounds gs+(7*m+i.val)))=wheel 0 i := by
  dsimp only
  rw [Circuit.allGenerations,controlled,a,started,complete]

theorem gone (σ : ι → Bool) (g : Formula ι) (a : g.value σ=false) :
    let gs := control g
    let w := Circuit.seed σ gs
    (read w (stamp w (Circuit.rounds gs+29))).ones=[] := by
  dsimp only
  rw [Circuit.allGenerations,controlled,a,exact,muted,empty]

theorem verdict (σ : ι → Bool) (g : Formula ι) :
    (∃t,line source (Circuit.seed σ (control g)) t=[]) ↔ g.value σ=false := by
  rw [Circuit.equivalent,controlled,exhaustion]

theorem site :
    ∃u v : Word,u.length=64 ∧ ∀b,literal (contact b)=u++[b]++v ∧
      ((∃t,line source (u++[b]++v) t=[]) ↔ b=false) := by
  obtain ⟨u,v,h,f⟩ := Circuit.marked [false,false,false,false] remainder
  refine ⟨u,v,h,fun b => ?_⟩
  have e : literal (contact b)=u++[b]++v := f b
  exact ⟨e,by rw [←e,Circuit.literalVerdict,exhaustion]⟩

theorem intervention (g : Formula ι) :
    ∃u v : Word,u.length=64 ∧ ∀σ,
      line source (Circuit.seed σ (control g)) (launch σ (control g))=
        u++[g.value σ]++v ∧
      ((∃t,line source (u++[!(g.value σ)]++v) t=[]) ↔ g.value σ=true) := by
  obtain ⟨u,v,h,f⟩ := site
  refine ⟨u,v,h,fun σ => ⟨?_,?_⟩⟩
  · exact (lit σ g).trans (f _).1
  rw [(f _).2]
  cases g.value σ <;> decide

end Rule30.ForwardLoom.Bobbin.Fifo.Clock42
