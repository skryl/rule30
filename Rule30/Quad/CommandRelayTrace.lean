import Rule30.Quad.CommandRelayAlarm

/-!
A table in physical time and coordinates. The second trajectory is
the same initial input 11, with only the bit at tick 7616 changed.
The tabulated addresses, reads and answers all differ.
-/
namespace Rule30.Quad.Command.Relay
open Stream
open Fresh (assign)

def Events (f : Nat → Row) (a b c d e : Bool) :=
  f 7616 1625=l0.code a ∧ f 15776 7=a ∧ f 15784 1=a ∧ f 20136 1=b ∧
  f 22304 2169=l1.code b ∧ f 33728 7=b ∧ f 33736 1=b ∧ f 37816 1=c ∧
  f 40256 2441=l2.code c ∧ f 51408 7=c ∧ f 51416 1=c ∧ f 57400 1=d ∧
  f 60384 2985=l3.code d ∧ f 75072 7=d ∧ f 75080 1=d ∧ f 78072 1=e

private theorem values {l : Link} {x : Row} {a b : Bool} (z : l.Readback x a b) :
    run x l.wait 7=a ∧ run x (l.wait+8) 1=a := by
  rw [run_add]
  exact ⟨z.2.2.1,z.2.2.2.1⟩

private theorem numbers {l : Link} {x : Row} {t : Nat} {a b : Bool}
    (z : l.Ordinary (run x t) a b) :
    run x (t+8) 1=a ∧ run x (t+l.time) l.address=l.code a ∧
    run x (t+l.time+l.wait) 7=a ∧ run x (t+l.time+l.wait+8) 1=a := by
  have e := values z.2.2.2
  simp only [run_add]
  exact ⟨z.1,z.2.2.1,e.1,by rw [run_add] at e;exact e.2⟩

set_option maxRecDepth 6000

theorem ordinary (p q : Bool) :
    Events (run (initial p q)) (Pair.nand p q) (!p || q)
      (Pair.nand p q) (!q || p) (Pair.nand p q) := by
  obtain ⟨a,b,c,d,_⟩ := unedited p q
  obtain ⟨t,u,v,_⟩ := points p q
  rw [node0] at a
  rw [t] at b
  rw [u] at c
  rw [v] at d
  obtain ⟨_,a₁,a₂,a₃⟩ := numbers a
  obtain ⟨b₀,b₁,b₂,b₃⟩ := numbers b
  obtain ⟨c₀,c₁,c₂,c₃⟩ := numbers c
  obtain ⟨d₀,d₁,d₂,d₃⟩ := numbers d
  exact ⟨a₁,a₂,a₃,b₀,b₁,b₂,b₃,c₀,c₁,c₂,c₃,d₀,d₁,d₂,d₃,(finalAnswers p q).1⟩

theorem alternative : Events experiment true false true false true := by
  simp [Events,experiment]
  obtain ⟨a,b,c,d,_⟩ := sustained
  obtain ⟨t,u,v,_⟩ := updates
  rw [t] at b
  rw [u] at c
  rw [v] at d
  have a₁ : replaced 1625=false := by rw [intervention.2,assign,if_pos rfl]
  obtain ⟨a₂,a₃⟩ := values a
  obtain ⟨b₀,b₁,b₂,b₃⟩ := numbers b
  obtain ⟨c₀,c₁,c₂,c₃⟩ := numbers c
  obtain ⟨d₀,d₁,d₂,d₃⟩ := numbers d
  exact ⟨a₁,a₂,a₃,b₀,b₁,b₂,b₃,c₀,c₁,c₂,c₃,d₀,d₁,d₂,d₃,(finalAnswers true true).2⟩

theorem contrast :
    Events (run (initial true true)) false true false true false ∧
    Events experiment true false true false true := ⟨ordinary true true,alternative⟩

end Rule30.Quad.Command.Relay
