import Rule30.TransitPanelProgram

/-!
Literal computation, physical response and persistent storage at
each visit. The first two operands and the modified target all
return as raw inputs. The spacer need not return.
-/
namespace Rule30.Transit.Panel.Port
open Ruler

variable (s : Port) (g : Program) (n : Nat)

def load := s.p*n+(s.dates g n).load
def write := s.p*n+(s.dates g n).write
def sense := s.p*n+(s.dates g n).sense

theorem order :
    s.p*n≤s.load g n ∧ s.load g n<s.write g n ∧ s.write g n<s.sense g n ∧
    s.sense g n<s.p*(n+1) ∧ s.p*(n+1)≤s.load g (n+1) := by
  have e := s.enough
  obtain ⟨a,b,c,d,f⟩ := s.schedule g n
  unfold load write sense
  rw [Nat.mul_succ]
  omega

theorem calendar {m : Nat} (h : Loop g m) :
    s.load g (16*m+n)=s.p*(16*m)+s.load g n ∧
    s.write g (16*m+n)=s.p*(16*m)+s.write g n ∧
    s.sense g (16*m+n)=s.p*(16*m)+s.sense g n := by
  simp only [load,write,sense,s.cyclic g h,Nat.mul_add,Nat.add_assoc,and_self]

namespace Ready
variable {s : Port} {y : Row}

theorem input (h : s.Ready y) :
    read (frame y (s.load g n)) s.j=(g.state n).act (read y s.j) := by
  rw [load,add]
  exact ((h.incoming n).early (s.entry g n)).trans (h.calibrated _ n)

theorem output (h : s.Ready y) :
    read (frame y (s.write g n)) s.j=(g.state (n+1)).act (read y s.j) := by
  rw [write,add]
  exact ((h.incoming n).late (s.exitCode g n)).trans (h.calibrated _ n)

theorem computes (h : s.Ready y) :
    read (frame y (s.write g n)) s.j=(g n).op.act (read (frame y (s.load g n)) s.j) := by
  rw [h.input,h.output,Program.next,Gate.composed]

theorem reloads (h : s.Ready y) :
    read (frame y (s.load g (n+1))) s.j=read (frame y (s.write g n)) s.j := by
  rw [h.input,h.output]

theorem controls (h : s.Ready y) :
    let u := read (frame y (s.load g n)) s.j
    Captures (frame y (s.write g n)) s.j (s.sense g n-s.write g n) ((g n).probe u.a u.b) := by
  have hi : (s.exitCode g n).late s.r<Packed.finish := (s.schedule g n).2.2.1
  have v := (h.incoming n).captures ((s.entry g n).test (g n).probe) hi
  rw [Code.tested,← (h.incoming n).early] at v
  dsimp only [load,write,sense]
  rw [add,add y,Nat.add_sub_add_left]
  exact v

theorem receive (h : s.Ready y) :
    let u := read (frame y (s.load g n)) s.j
    let w := frame y (s.write g n)
    listen (frame y (s.sense g n)) s.j =
      (listen w s.j ^^ bias w s.j (s.sense g n-s.write g n) ^^
        ((read w s.j).d && (g n).probe u.a u.b)) := by
  have v := h.controls g n (frame y (s.write g n)) (fun _ _ => rfl)
  rw [← add,Nat.add_sub_of_le (Nat.le_of_lt (s.order g n).2.2.1)] at v
  exact v

end Ready
end Rule30.Transit.Panel.Port
