import Rule30.PentaPostEntrance
import Rule30.PentaPostRule

/-! An arbitrary preinstalled eastern receiver gives the same
single-column firing obstruction, even if arming is delayed until
the first input arrival. -/
namespace Rule30.Penta.Post.Entrance
set_option Elab.async false
open Literal (Bell repeatOne)
variable {rows : Signal → Row} {i : Int} {D n m : Nat}

def watch (i : Int) (x : Row) (A : Nat) : Signal := fun d => observe i x (A+d)

theorem forced (h : Open rows i D n) (b : Bell m) (l : m≤n) (A : Nat) (a : A≤D)
    (u : Signal) (f : b.Fired (watch i (rows u) A)) :
    ∃v : Signal,∃d,A+d<D+m ∧ ∀w : Signal,(∀j<m,w j=v j) →
      b.event (watch i (rows w) A) d=true := by
  obtain ⟨t,y⟩ := f
  obtain ⟨p,d,g,r,k⟩ := b.compact (D-A) y
  let v := wire (mask rows i D) (fun s => p (D-A+s))
  refine ⟨v,d,by omega,?_⟩
  intro w z
  refine (b.same ?_).trans k
  intro j s
  by_cases e : j<D-A
  · rw [←g j e,watch,watch]
    exact same h w u (by omega) (fun _ a => by omega)
  have t : A+j=D+(j-(D-A)) := by omega
  have x : j-(D-A)<n := by omega
  rw [watch,same h w v (by omega) (fun _ q => z _ (by omega)),t]
  have f := free h (fun s => p (D-A+s)) x
  exact f.trans (congrArg p (by omega))

def word (n : Nat) (u : Signal) : List Bool :=
  (List.ofFn fun i : Fin n => u i.val).reverse

theorem zero (n : Nat) : word n (fun _ => false)=List.replicate n false := by
  refine List.ext_getElem (by simp [word]) ?_
  intro i l g
  simp [word,List.getElem_reverse]

theorem high {u : Signal} {j : Nat} (l : j<n) (e : u j=true) : true∈word n u := by
  simp only [word,List.mem_reverse,List.mem_ofFn]
  exact ⟨⟨j,l⟩,e⟩

theorem decision (h : Open rows i D n) (b : Bell m) (l : m<n) (A : Nat) (a : A≤D) :
    ¬∀u,b.Fired (watch i (rows u) A) ↔
      Halts CTS.next CTS.halted (CTS.initial repeatOne (word n u)) := by
  intro y
  have f := (y (fun _ => false)).mpr (by rw [zero];exact Literal.empty ..)
  obtain ⟨v,d,_,g⟩ := forced h b (Nat.le_of_lt l) A a _ f
  let w : Signal := fun j => if j=m then true else v j
  have r : true ∈ word n w := high l (if_pos rfl)
  apply Literal.never r
  exact (y w).mp ⟨d,g w (fun _ z => if_neg (Nat.ne_of_lt z))⟩

theorem quiet (h : Open rows i D n) (b : Bell m) (l : m≤n) (A : Nat) (a : A≤D)
    (silence : ∀u d,A+d<D+m → b.event (watch i (rows u) A) d=false)
    (u : Signal) : ¬b.Fired (watch i (rows u) A) := by
  intro f
  obtain ⟨v,d,t,g⟩ := forced h b l A a u f
  have z := g v (fun _ _ => rfl)
  rw [silence _ _ t] at z
  contradiction

end Rule30.Penta.Post.Entrance
