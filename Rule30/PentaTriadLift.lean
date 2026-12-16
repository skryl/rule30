import Rule30.PentaTriadPass

namespace Rule30.Penta.Triad
open Rule30.Penta.Counter
open Counter.Symbol
set_option Elab.async false
set_option maxRecDepth 4096
variable {Q : Type} {p : Program Q} {i j k : Q} {q t b z : Bool} {r : Bool}
variable {s : Two.Config Q}
open Token
variable {a : Token Q} {u v w y : Word Q}

variable {L K : Counter.Tape Q}

theorem lift (g : Scan (controller p) r q L t K) (h : Live p L) :
    Pass p q (encoded L) t (encoded K) := by
  induction g with
  | nil => exact Pass.nil _ _
  | @cons a s w t z hw hr hv rest ih =>
    obtain ⟨i,r,c,e,f⟩ := h a List.mem_cons_self
    subst a
    have u := (entered f r c hv).prepend (ih (fun a m => h a (List.mem_cons_of_mem _ m)))
    simpa only [encoded,List.map_append,List.map_cons] using u

def Cells (f : Label Q) (L : Counter.Tape Q) := ∀a∈L,∃c,a=f c

theorem inBlock (f : Label Q) (n : Nat) : Cells f (Counter.block f n) := by
  have wingOnly (b : Bool) : Cells f (wing f b n) := by
    intro a h
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
    exact ⟨_,rfl⟩
  intro a h
  rcases List.mem_append.mp h with u|v
  · rcases List.mem_append.mp u with w|w
    · exact wingOnly _ _ w
    simp only [middle,List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  exact wingOnly _ _ v

theorem live (h : p i≠.halt) (r : Bool) (n : Nat) :
    Live p (Counter.block (current i r) n) := by
  intro a m
  obtain ⟨c,d⟩ := inBlock _ n a m
  exact ⟨i,r,c,d,h⟩


theorem liveAll (h : p i≠.halt) (m n : Nat) :
    Live p (Counter.input ⟨i,m,n⟩) := by
  intro a l
  rcases List.mem_append.mp l with v|v
  · exact live h false m _ v
  exact live h true n _ v

theorem plain (g : Cycle (controller p) L K) (h : Live p L)
    (a : ∀b∈L,(controller p).wrap b=false ∧ (controller p).last b=false) :
    Pass p false (encoded L) false (encoded K) := by
  cases g with
  | @plain u k x v y pre post =>
    cases u with
    | nil =>
      cases pre
      rw [List.append_nil]
      exact lift post h
    | cons b w =>
      have r := (pre.flags (i:=b) List.mem_cons_self).1
      have s := (a b (by simp)).1
      rw [s] at r
      contradiction
  | global _ _ z _ =>
    have f := (a _ (List.mem_append_right _ List.mem_cons_self)).2
    rw [f] at z
    contradiction


end Rule30.Penta.Triad
