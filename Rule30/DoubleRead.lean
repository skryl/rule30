import Rule30.DoubleMachine
import Rule30.DoubleRecall

/-!
A launch row, the location of its last one and the table convention
suffice to recover both signed integers. The decoder searches the
dates of the two zero events with increasing fuel. Any sufficiently
large finite bound works. No launch number or original input is used.
-/
namespace Rule30.Double
namespace Compiler
open Mask
variable (c : Compiler) (m : Table) (s : State)

def edge := c.position m s+27

theorem first_edge : firstDate (c.edge m s)=c.origin m s := by
  have := c.panel.short
  unfold firstDate edge position
  omega

theorem rightmost : Edge (c.install m s) (c.edge m s) :=
  strip_edge (c.controller m s) (code_lead m s)

theorem read_port : header (c.install m s) (c.edge m s)=code m s :=
  strip_header (c.controller m s) (code_lead m s).2

theorem recover (i : Int) :
    recall (c.install m s) (c.edge m s) (64*i)=c.install m (atTime m s i) := by
  unfold recall
  split
  · rw [show (64*i).toNat=64*i.toNat by omega,launch,Int.toNat_of_nonneg (by omega)]
  let n := (64*(-i)).toNat
  have h : run (c.install m (atTime m s i)) n=c.install m s := by
    rw [show n=64*(-i).toNat by unfold n;omega,launch,atTime_add,
      show i+↑(-i).toNat=0 by omega,atTime_zero]
  have e : ∀ j>c.edge m s-↑n, c.install m (atTime m s i) j=false := by
    intro j hj
    apply (c.rightmost m (atTime m s i)).2
    rw [edge,position_atTime]
    unfold edge n at hj
    omega
  rw [show (-(64*i)).toNat=n by unfold n;omega,← h]
  exact rewind.exact e

theorem tag_at (i : Int) :
    signal (recall (c.install m s) (c.edge m s) (64*i))=(atTime m s i).tag := by
  rw [recover]
  exact (c.now _ _).1

private theorem find (f : Nat → Bool) (fuel : Nat) (enough : span m s+c.padding≤fuel)
    (hit : ∃ t, f (atTime m s t).tag=true) (zero : f 0=false) :
    ∃ i, findDate (c.install m s) (c.edge m s) fuel f=some i ∧ f (atTime m s i).tag=true := by
  obtain ⟨t,h⟩ := hit
  have active : (atTime m s t).tag≠0 := by
    intro e
    rw [e,zero] at h
    contradiction
  have b := bounds active
  have d := span_eq m s
  rw [← c.tag_at m s t] at h
  obtain ⟨i,e,p⟩ := findDate.found (fuel:=fuel) (by rw [first_edge,origin];omega)
    (by rw [first_edge,origin];omega) h
  rw [c.tag_at] at p
  exact ⟨i,e,p⟩

theorem decode {fuel : Nat} (enough : span m s+c.padding≤fuel) :
    decodeWith (restore m) (c.install m s) (c.edge m s) fuel=some s := by
  obtain ⟨b,hb⟩ := exists_b_zero m s
  obtain ⟨d,hd⟩ := exists_c_zero m s
  obtain ⟨i,e,u⟩ := c.find m s (fun v => decide (v%2=1)) fuel enough
    ⟨b,decide_eq_true ((State.tag_b _).mpr hb)⟩ rfl
  obtain ⟨j,g,v⟩ := c.find m s (fun v => decide (2≤v)) fuel enough
    ⟨d,decide_eq_true ((State.tag_c _).mpr hd)⟩ rfl
  have a : (⟨Port.readA (header (c.install m s) (c.edge m s))%16,by omega⟩ : Fin 16)=s.a := by
    apply Fin.ext
    dsimp only
    rw [read_port,(Mask.read m s).1,Nat.mod_eq_of_lt s.a.isLt]
  have result := restore_eq m s i j ((State.tag_b _).mp (of_decide_eq_true u))
    ((State.tag_c _).mp (of_decide_eq_true v))
  simp [decodeWith,a,e,g,result]

/-- Even if the two compiler implementations differ, equal rows with
the same parity convention represent equal states. -/
theorem injective {c d : Compiler} {m : Table} {s r : State}
    (h : c.install m s=d.install m r) : s=r := by
  have e : c.edge m s=d.edge m r := Edge.unique (h ▸ c.rightmost m s) (d.rightmost m r)
  have a := c.decode m s (fuel:=span m s+span m r+c.padding+d.padding) (by omega)
  rw [h,e,d.decode m r (by omega)] at a
  exact (Option.some.inj a).symm

end Compiler
end Rule30.Double
