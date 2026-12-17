import Rule30.PentaTollSwiftBootSoloTurnaround

/-! Alternating transfers. The count at zero grows by four per
episode. First reports of successive episodes are separated by
exactly (b+3)(b+8) receiver turns. Only a finite prefix of ordered
pickups is needed for any finite number of episodes. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer
open Down (q zero)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

def gap (b : Nat) := (b+3)*(b+8)
def date (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => date b n + gap (b+4*n)

theorem gapParts (b : Nat) : gap b=b+8+width (b+2) 2*(b+2) := by
  rw [gap,Nat.mul_comm,show b+3=b+2+1 by omega,Nat.mul_succ,
    show width (b+2) 2=b+8 by unfold width;omega,Nat.add_comm]

theorem large (b : Nat) : b+8≤gap b := by rw [gapParts];omega

theorem after (b n : Nat) : n≤date b n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have := large (b+4*n)
    rw [date]
    omega

variable {x : Row} {j a b n : Nat}

theorem finish (h : Live x) (t : q x j=false)
    (v : Valid x j (word a b) (width a b*a)) :
    let k := width a b*a
    q x (j+k)=false ∧ pending x j (word a b) k=word 0 (b+a) ∧
      ∀i,i<k → alarm x (j+i)=false := by
  induction a generalizing j b with
  | zero => exact ⟨t,rfl,fun i l=>by simp at l⟩
  | succ a ih =>
    dsimp only at *
    have s := (block x j (word (a+1) b) []).1
    rw [List.append_nil,size,terms] at s
    rw [Nat.mul_succ,Nat.add_comm _ (width (a+1) b),split,s] at v
    obtain ⟨f,g⟩ := v
    rw [update h t f] at g
    have u : width (a+1) b*a=width a (b+1)*a := by rw [length]
    rw [u] at g
    obtain ⟨w,y,z⟩ := ih f.reset g
    rw [Nat.mul_succ,Nat.add_comm _ (width (a+1) b),←Nat.add_assoc,compose,update h t f,u,show b+(a+1)=b+1+a by omega]
    refine ⟨w,y,?_⟩
    intro i l
    by_cases r : i<width (a+1) b
    · exact f.clear h i r
    rw [show j+i=j+width (a+1) b+(i-width (a+1) b) by omega]
    exact z _ (by omega)

theorem episode (h : Live x) (t : q x j=false) (v : Valid x j (word 0 b) (gap b)) :
    q x (j+gap b)=false ∧ pending x j (word 0 b) (gap b)=word 0 (b+4) ∧
      report x j (gap b) := by
  rw [gapParts,split] at v
  obtain ⟨f,g⟩ := v
  obtain ⟨a,r,m⟩ := turnaround h t f
  rw [m] at g
  obtain ⟨w,y,z⟩ := finish h a g
  rw [gapParts,←Nat.add_assoc,compose,m,show b+4=2+(b+2) by omega]
  refine ⟨w,y,⟨r.1,?_⟩⟩
  intro i l u
  by_cases e : i<b+8
  · exact r.2 _ l e
  rw [show j+i=j+(b+8)+(i-(b+8)) by omega]
  exact z _ (by omega)

theorem atDate (h : Live x) (t : q x j=false)
    (v : Valid x j (word 0 b) (date b n)) :
    q x (j+date b n)=false ∧ pending x j (word 0 b) (date b n)=word 0 (b+4*n) := by
  induction n with
  | zero => exact ⟨t,rfl⟩
  | succ n ih =>
    rw [date,split] at v
    obtain ⟨u,g⟩ := ih v.1
    have f := v.2
    rw [g] at f
    have k := episode h u f
    rw [date,←Nat.add_assoc,compose,g,show b+4*(n+1)=b+4*n+4 by omega]
    exact ⟨k.1,k.2.1⟩

theorem cadence (h : Live x) (t : q x j=false)
    (v : Valid x j (word 0 b) (date b (n+1))) :
    report x (j+date b n) (gap (b+4*n)) := by
  rw [date,split] at v
  obtain ⟨u,g⟩ := atDate h t v.1
  have f := v.2
  rw [g] at f
  exact (episode h u f).2.2

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer
