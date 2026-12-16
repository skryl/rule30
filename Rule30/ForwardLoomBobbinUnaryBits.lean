import Rule30.ForwardLoomBobbinUnary

/-! The same infinite family of distinguishable prefixes occurs
already on a fixed X/Y input with a single trailing zero. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Triangle
open HiddenTile.Ivy.Fifo (Word line)

def bits : Word := [true,false,false,false]
def signal (t : Nat) := t%5=2 ∧ tip (line source (load bits) t)=true

theorem copy (t : Nat) (l : 9≤t) :
    line source (load bits) (40+t)=line source seed t := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction u with
  | zero => rfl
  | succ u ih =>
    change line source (load bits) ((40+(9+u))+1)=line source seed ((9+u)+1)
    have e : HiddenTile.Ivy.Fifo.table source (40+(9+u))=
        HiddenTile.Ivy.Fifo.table source (9+u) := by
      change birth (phase (40+(9+u)))=birth (phase (9+u))
      apply congrArg birth
      apply Fin.ext
      change (40+(9+u))%5=(9+u)%5
      omega
    rw [HiddenTile.Ivy.Fifo.tick,HiddenTile.Ivy.Fifo.tick _ seed,e,ih]

theorem late (t : Nat) (l : 9≤t) : signal (40+t) ↔ event t := by
  rw [signal,copy _ l,event,show (40+t)%5=t%5 by omega]

theorem separates (i j : Nat) (l : i<j) :
    ∃k,signal (i+k) ∧ ¬signal (j+k) := by
  obtain ⟨k,a,b⟩ := distinguish (i+9) (j+9) (by omega)
  refine ⟨49+k,?_⟩
  rw [show i+(49+k)=40+(i+9+k) by omega,show j+(49+k)=40+(j+9+k) by omega,
      late _ (by omega),late _ (by omega)]
  exact ⟨a,b⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Triangle
