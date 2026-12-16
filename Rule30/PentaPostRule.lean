import Rule30.PentaPostCylinder

/-! A genuine one-rule cyclic tag decision cannot be recognized
by any continuously armed finite-state detector on these literal
stationary traces. The tag machine keeps a one forever. -/
namespace Rule30.Penta.Post.Literal
set_option Elab.async false
open HiddenTile.Ivy.Fifo (line tick takeOne table)
variable {m n : Nat} {w : List Bool}

def repeatOne : CTS.Program := ⟨1,by decide,fun _ => [true]⟩

theorem keeps (h : true∈w) (i : Nat) : true∈line repeatOne w i := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [tick]
    change true∈takeOne [true] (line repeatOne w i)
    cases e : line repeatOne w i with
    | nil => simp [e] at ih
    | cons b l => cases b <;> simp_all [takeOne]

theorem never (h : true∈w) : ¬Halts CTS.next CTS.halted (CTS.initial repeatOne w) := by
  rintro ⟨n,f⟩
  have a := keeps h n
  change line repeatOne w n=[] at f
  rw [f] at a
  contradiction

theorem empty (p : CTS.Program) (n : Nat) :
    Halts CTS.next CTS.halted (CTS.initial p (List.replicate n false)) := by
  have g (i : Nat) (u : i≤n) :
      line p (List.replicate n false) i=List.replicate (n-i) false := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [tick,ih (by omega),show n-i=n-(i+1)+1 by omega,List.replicate_succ,takeOne]
      rfl
  refine ⟨n,?_⟩
  change line p (List.replicate n false) n=[]
  rw [g _ (Nat.le_refl _),Nat.sub_self,List.replicate_zero]

theorem decision (c : CTS.Program) (b : Bell m) (l : m<n) :
    ¬∀x:List Bool,x.length=n →
      (b.sounds c x ↔ Halts CTS.next CTS.halted (CTS.initial repeatOne x)) := by
  intro h
  have len : (List.replicate n false).length=n := List.length_replicate
  have p := (h _ len).mpr (empty repeatOne n)
  obtain ⟨z,s,d,_,f⟩ := b.cylinder p (by omega)
  let v := true :: List.replicate (n-(m+1)) false
  have y : v.length+m=n := by simp only [v,List.length_cons,List.length_replicate];omega
  have a : (v++z).length=n := by rw [List.length_append];omega
  exact never (w:=v++z) (by simp [v]) ((h _ a).mp ⟨d,f v (by omega)⟩)

theorem one_rule (b : Bell m) :
    ¬∀x,b.sounds repeatOne x ↔ Halts CTS.next CTS.halted (CTS.initial repeatOne x) :=
  fun h => decision repeatOne b (Nat.lt_succ_self m) (fun _ _ => h _)

end Rule30.Penta.Post.Literal
