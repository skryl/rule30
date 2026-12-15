import Rule30.DoublePortWideRead
import Rule30.DoublePortMaskRead

/-!
With four low digits in total, the parity writes have a further
effect. Each write subtracting one from an even register reverses
the next digit. The two extra rays restore their representation
in time for the next command.
-/
namespace Rule30.Double.Wide
open Ruler Rotor.Front.Pair.Compass
open Switch (Strip)
open Mask (Table)

private theorem two_bits (z : Int) :
    (decide (z%2=1)).toNat+2*(high z).toNat=(z%4).toNat := by
  by_cases p : z%2=1 <;> by_cases u : z/2%2=1 <;> simp [high,p,u] <;> omega

theorem same_residues {m : Table} {s r : State} :
    code m s=code m r ↔ s.a=r.a ∧ s.b%4=r.b%4 ∧ s.c%4=r.c%4 := by
  constructor
  · intro h
    have u : Mask.code m s=Mask.code m r := by rw [← top,← top,h]
    obtain ⟨a,p,q⟩ := Mask.same_residues.mp u
    have b : high s.b=high r.b := by rw [← observe_b m s,← observe_b m r,h,a]
    have c : high s.c=high r.c := by
      have x := observe_c m s
      rw [h,a] at x
      exact x.symm.trans (observe_c m r)
    have z := two_bits s.b
    have w := two_bits s.c
    unfold State.p at p
    unfold State.q at q
    rw [p,b,two_bits] at z
    rw [q,c,two_bits] at w
    exact ⟨a,by omega,by omega⟩
  · rintro ⟨a,b,c⟩
    let i := (s.b-r.b)/4
    let j := (s.c-r.c)/4
    have e : s=r.shift (2*i) (4*j) := by
      simp only [State.shift,← a]
      rw [show r.b+2*(2*i)=s.b by unfold i;omega,
        show r.c+4*j=s.c by unfold j;omega]
    rw [e,code,code,Mask.lift_shift,word_shift]

private theorem borrow (z : Int) (d : Bool) :
    high (z-d.toNat)=(high z ^^ (d && !decide (z%2=1))) := by
  cases d <;> by_cases l : z%2=1 <;> by_cases h : z/2%2=1 <;>
    simp [high,l,h] <;> omega

theorem borrows (m : Table) (s : State) :
    high (Mask.step m s).b=(high s.b ^^ (decide (s.a≠0) && !s.p)) ∧
    high (Mask.step m s).c=(high s.c ^^ ((s.p ^^ m s.a) && !s.q)) := by
  refine ⟨?_,borrow _ _⟩
  have a := borrow s.b (decide (s.a≠0))
  by_cases z : s.a=0 <;> simp [Mask.step,State.next,State.p,z] at a ⊢ <;> exact a

variable {x : Row} {j : Int}

def readC (m : Table) (a : Fin 16) (x : Row) (j : Int) :=
  frame x (cDelay m a).1 j ^^ frame x (cDelay m a).2 (j+1)

theorem command (m : Table) (s : State) (h : Strip x j (code m s)) :
    let y := frame x 64
    let a := State.down s.a
    x (j+3)=s.p ∧ frame x (Mask.delay m s.a) (j+2)=s.q ∧
    frame x (bDelay s.a) (j+1)=high s.b ∧ readC m s.a x j=high s.c ∧
    frame y (bDelay a) (j+1)=(high s.b ^^ (decide (s.a≠0) && !s.p)) ∧
    readC m a y j=(high s.c ^^ ((s.p ^^ m s.a) && !s.q)) ∧
    Strip y j (code m (Mask.step m s)) := by
  obtain ⟨p,q,_⟩ := Mask.command m s (upper m s h)
  rw [show j+2+1=j+3 by omega] at p
  obtain ⟨u,v⟩ := digits m s h
  have k : Strip (frame x 64) j (code m (Mask.step m s)) := by
    rw [← code_step]
    exact h.after 64
  obtain ⟨u',v'⟩ := digits m (Mask.step m s) k
  exact ⟨p,q,u,v,u'.trans (borrows m s).1,v'.trans (borrows m s).2,k⟩

end Rule30.Double.Wide
