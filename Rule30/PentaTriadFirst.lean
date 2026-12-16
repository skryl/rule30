import Rule30.PentaTriadLift

namespace Rule30.Penta.Triad
open Rule30.Penta.Counter
open Counter.Symbol
set_option Elab.async false
set_option maxRecDepth 4096
variable {Q : Type} {p : Program Q} {i j k : Q} {q t b z : Bool} {r : Bool}
variable {s : Two.Config Q}
open Token
variable {a : Token Q} {u v w y : Word Q}

theorem incX (e : p i=.incX j) (m n : Nat) :
    Pass p false (beginAt ⟨i,m,n⟩) false (beginAt ⟨j,m+1,n⟩) := by
  have h := liveAll (p:=p) (i:=i) (by rw [e]; nofun) m n
  apply plain (Counter.incX e m n) h
  intro a g
  obtain ⟨j',r,c,rfl,z⟩ := h a g
  have same : j'=i := by
    rcases List.mem_append.mp g with t|t
    · obtain ⟨d,f⟩ := inBlock (current i false) m _ t
      exact (Symbol.current.inj f).1
    obtain ⟨d,f⟩ := inBlock (current i true) n _ t
    exact (Symbol.current.inj f).1
  subst j'
  cases r <;> cases c <;> simp [controller,rule,e] <;> exact ⟨rfl,rfl⟩

theorem incY (e : p i=.incY j) (m n : Nat) :
    Pass p false (beginAt ⟨i,m,n⟩) false (beginAt ⟨j,m,n+1⟩) := by
  have h := liveAll (p:=p) (i:=i) (by rw [e]; nofun) m n
  apply plain (Counter.incY e m n) h
  intro a g
  rcases List.mem_append.mp g with t|t
  · obtain ⟨d,rfl⟩ := inBlock (current i false) m _ t
    simp [controller,rule,e]
    exact ⟨rfl,rfl⟩
  obtain ⟨d,rfl⟩ := inBlock (current i true) n _ t
  cases d <;> simp [controller,rule,e] <;> exact ⟨rfl,rfl⟩


end Rule30.Penta.Triad
