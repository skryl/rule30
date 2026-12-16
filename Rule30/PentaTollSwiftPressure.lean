import Rule30.PentaTollSwiftNine
import Rule30.PentaTollSwiftGaps
import Rule30.PentaTollSwiftMemory
import Rule30.PentaTollEyePair

/-! On this schedule even an immediately halting source requires
aperiodic columns. The result constrains the entire time histories,
including ticks between Swift samples. -/
namespace Rule30.Penta.Toll.Swift
set_option Elab.async false

theorem Flow.Ordered.late {Q : Type} {f : Flow Q} (o : f.Ordered)
    (e : f.Consistent) (t : Nat) : ∃i,t≤i ∧ f.incoming i=true := by
  obtain ⟨j,n,b⟩ := o.cycle e t
  have l := b.lower
  apply Classical.byContradiction
  intro h
  apply b.busy.current
  apply Nine.Code.blank
  intro i _
  exact Bool.eq_false_iff.mpr (fun a => h ⟨_,by omega,a⟩)

theorem Flow.Ordered.lateOutput {Q : Type} {f : Flow Q} (o : f.Ordered)
    (e : f.Consistent) (d : 0<f.width) (t : Nat) : ∃k,t≤k ∧ f.outgoing k=true := by
  obtain ⟨j,n,b⟩ := o.cycle e t
  have l := Nat.le_trans b.lower (Nat.le_mul_of_pos_left j d)
  have g := b.busy.next.current
  rw [(e.sweep j n).2.1] at g
  apply Classical.byContradiction
  intro h
  apply g
  apply Nine.Code.blank
  intro i _
  exact Bool.eq_false_iff.mpr (fun a => h ⟨_,by omega,a⟩)

namespace Nine
open Eye (Changing Aperiodic)
variable {p : Two.CM.Table} {σ : Two.CM.State} {x : Row}

theorem voiceChanging (h : Aperiodic (voice x)) : Changing x (-1) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨t,r,l,z⟩ := Eye.steady bad
  obtain ⟨j,b,d⟩ := h (3*t) (3*r) (by omega)
  have a : t≤length*(j/3)+offset (j%3) := by unfold length;omega
  apply d
  rw [voice,voice,show (j+3*r)%3=j%3 by omega,show (j+3*r)/3=j/3+r by omega,
    Nat.mul_add,Nat.mul_comm length r,
    show length*(j/3)+r*length+offset (j%3)=length*(j/3)+offset (j%3)+r*length by omega]
  exact z.multiply length _ a

theorem hearChanging {p : Program} {d : Nat} (h : Repeats p d)
    (v : Aperiodic (receive p x)) : Aperiodic (pickup x) := by
  rw [←readBack]
  intro t r l
  obtain ⟨j,b,g⟩ := v (t+1) (r*d) (Nat.mul_pos l h.1)
  have cycle (n : Nat) : p (j-1+n*d)=p (j-1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul,←Nat.add_assoc,h.2,ih]
  apply Classical.byContradiction
  intro bad
  have same (n : Nat) : contacts x (j+r*n)=contacts x j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      have f : contacts x (j+r*n+r)=contacts x (j+r*n) :=
        Decidable.byContradiction (fun q => bad ⟨_,by omega,q⟩)
      exact f.trans ih
  apply g
  rw [receive,receive,show j+r*d-1=j-1+r*d by omega,cycle,same]

theorem pressureFor {Q : Type} (u : Sender Q) {d : Nat}
    (e : Fits x u.program) (r : Repeats u.program d) (o : (u.flow x).Ordered)
    (gaps : ∀t d,∃j,t≤j ∧ (∀i,i<d → receive u.program x (j+i)=false) ∧
      (∀i,i<3*d → voice x (3*j+i)=false)) :
    Changing x (-1) ∧ Changing x 4 ∧ Changing x 220 ∧
    (∀i : Int,-1≤i → Changing x i ∨ Changing x (i+1)) := by
  have v : Aperiodic (receive u.program x) := by
    apply Code.mismatch (o.late (u.consistent e))
    intro t d
    obtain ⟨j,l,g,_⟩ := gaps t d
    exact ⟨_,l,g⟩
  have m : Changing x (-1) := by
    apply voiceChanging
    apply Code.mismatch (o.lateOutput (u.consistent e) (by exact Nat.zero_lt_succ _))
    intro t d
    obtain ⟨j,l,_,g⟩ := gaps t d
    exact ⟨3*j,by omega,fun _ h => g _ (by omega)⟩
  refine ⟨m,?_,?_,fun _ l => m.pair l⟩
  · apply v.unsample 0 0 length (by decide)
    intro j _
    rw [Nat.add_zero,Nat.sub_zero]
    exact (e.data j).1.symm
  apply (hearChanging r v).unsample 0 344 length (by decide)
  intro j l
  rw [pickup,if_neg (by omega),Nat.add_zero]

theorem pressure (e : Fits x cards) (g : Routes p σ x) :
    Changing x (-1) ∧ Changing x 4 ∧ Changing x 220 ∧
    (∀i : Int,-1≤i → Changing x i ∨ Changing x (i+1)) := by
  have gaps := Code.Pipe.gaps g (Eye.begins _) (noSpontaneous e)
  rw [←readBack] at gaps
  exact pressureFor (unit (Triad.instanceFor p σ)) e periodic (ordered p σ x e g) gaps

theorem memory (e : Fits x cards) (g : Routes p σ x) : Remote x cards fixed.period := by
  have o := ordered p σ x e g
  let u := unit (Triad.instanceFor p σ)
  apply remote periodic e (o.late (u.consistent e))
  intro t d
  obtain ⟨j,l,a,_⟩ := Code.Pipe.gaps g (Eye.begins _) (noSpontaneous e) t d
  rw [←readBack] at a
  exact ⟨j,l,a⟩

end Nine
end Rule30.Penta.Toll.Swift
