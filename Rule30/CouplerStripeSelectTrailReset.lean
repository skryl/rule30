import Rule30.CouplerStripeSelectTrailCode

/-! Only the initial address changes. After any number of pass-throughs, a constant command hides that address for the whole next write. A single cell then returns it. -/
namespace Rule30.WriteChain.Select.Trail
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Switch.Register (right advance start)

theorem flip (xs : List Code.Entry) (k : Int) :
    (Code.seed xs false k ^^ Code.seed xs true k)=decide (k=Code.size xs) := by
  have g := Code.bound xs
  rw [Code.seed,Code.seed]
  split
  · rw [decide_eq_false (by omega)];rfl
  split
  · rw [decide_eq_false (by omega),Bool.xor_self]
  split
  · rw [decide_eq_true (by omega)];rfl
  rw [Bool.xor_self,decide_eq_false (by assumption)]

theorem compact (k : Nat) (p f : Bool) (s : Record) (ys : List Record) (b : Bool) :
    let x := Code.seed (Code.short (straight k++mode p p f::s::ys)) b
    let u := 64*k+64
    let j := (128*↑ys.length:Int)
    right x u (j+128)=(p ^^ f) ∧
    right x u (j+128+2)=(p ^^ b) ∧
    Match (right x (u+64)) j (output s (p ^^ f)) 7 ∧
    right x (u+64+1) (j+6)=(s.q ^^ f ^^ b) := by
  have h := sameAddress (Code.short (straight k)) 0 p f (0,s) (Code.short ys) b
  have a : Code.size (Code.short ys)=128*↑ys.length := by
    rw [Code.size,Code.length]
    omega
  have e : Code.value (Code.short (straight k)) b=b := by
    simp [Code.value,Code.short,Function.comp_def,through]
  rw [Code.length,length,e,Code.grow,a] at h
  simpa [Code.short,port,delay] using h

theorem reset (k : Nat) (p f a : Bool) (ys : List Record) :
    let rs := Code.short (straight k++mode p p f::mode a f true::ys)
    let x := Code.seed rs false
    let y := Code.seed rs true
    let v := 64*k+64+64
    let j := (128*↑ys.length:Int)
    (∀i,(x i ^^ y i)=decide (i=Code.size rs)) ∧
    (∀w : Nat,w<7 → right x v (j+↑w)=right y v (j+↑w)) ∧
    right x (v+1) (j+6)=false ∧ right y (v+1) (j+6)=true := by
  dsimp only
  obtain ⟨_,_,u,c⟩ := compact k p f (mode a f true) ys false
  obtain ⟨_,_,w,d⟩ := compact k p f (mode a f true) ys true
  refine ⟨flip _,fun z l => (u z l).trans (w z l).symm,?_,?_⟩
  · simpa [mode] using c
  simpa [mode] using d

end Rule30.WriteChain.Select.Trail
