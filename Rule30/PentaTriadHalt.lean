import Rule30.PentaTriadInstruction

namespace Rule30.Penta.Triad
open Rule30.Penta.Counter
open Counter.Symbol
set_option Elab.async false
set_option maxRecDepth 4096
variable {Q : Type} {p : Program Q} {i j k : Q} {q t b z : Bool} {r : Bool}
variable {s : Two.Config Q}
open Token
variable {a : Token Q} {u v w y : Word Q}

/-- At halt every token reports, reproduces itself and leaves the phase low. -/
theorem halted (e : p i=.halt) (u : Word Q)
    (h : ∀a∈u,∃r c,a=base (current i r c)) :
    read p false u=⟨false,u,!u.isEmpty⟩ := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨r,c,rfl⟩ := h _ List.mem_cons_self
    have g := ih (fun a m => h a (List.mem_cons_of_mem _ m))
    simp only [read,prepend,emit,toggle,alert,e,Counter.first,change]
    simp only [Bool.false_xor,g]
    rfl

theorem forever (h : Two.stopped p s) :
    read p false (beginAt s)=⟨false,beginAt s,true⟩ := by
  have f : ∀a∈beginAt s,∃r c,a=base (current s.pc r c) := by
    intro a l
    obtain ⟨b,t,rfl⟩ := List.mem_map.mp l
    rcases List.mem_append.mp t with u|u
    · obtain ⟨c,e⟩ := inBlock (current s.pc false) s.x _ u
      exact ⟨false,c,congrArg base e⟩
    obtain ⟨c,e⟩ := inBlock (current s.pc true) s.y _ u
    exact ⟨true,c,congrArg base e⟩
  have a := halted (p:=p) (i:=s.pc) h _ f
  have n := Counter.input_ne s
  have b : (beginAt s).isEmpty=false := by
    unfold beginAt encoded
    cases e : Counter.input s with
    | nil => contradiction
    | cons => rfl
  rw [b] at a
  exact a


end Rule30.Penta.Triad
