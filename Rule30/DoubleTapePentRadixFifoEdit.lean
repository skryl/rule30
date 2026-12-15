import Rule30.DoubleTapePentRadixFifoTag

/-!
The two pending sites are independent causes. From either one-bit
intervention we recover both a valid station and the complete
remaining stream, with no alarm during the partial pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo
open Two.Feedback Routing.Op Ruler
set_option Elab.async false

variable {x y : Row} {p : Schedule} {i t : Nat} {r : Block} {b : Bits}
variable {q : State}

private theorem staged.quiet (h : staged r x (tail p i) b)
    (a : Ready p (i+1) (run x 6021) (dest r b)) (l : t<6021) :
    ¬Watch.alarm.fires (run x t) := by
  intro f
  have s := Watch.fires.mp f
  by_cases small : t+545≤4166
  · have u := Watch.burst h.aperture
    obtain ⟨w,v,e⟩ := s.burst
    have tag : ∀ k≥(-4986:Int),Quad.shield 464 (Five.Guarded.after x 573 1037) k=
        shift (run x 573) (-464) k := by
      intro k lo
      rw [Quad.shield,if_neg (by unfold Quad.cells;omega),Five.Guarded.after,shift,shift,frame]
      congr 1
      omega
    have eq : ∀ j≥(-820:Int),
        run (Quad.shield 464 (Five.Guarded.after x 573 1037)) (t+545) j=w j := by
      intro j lo
      have d := Ruler.same tag (t+545) (j-↑(t+545:Nat)) (by omega)
      rw [move,shift,frame,frame,Int.sub_add_cancel,
        show j-↑(t+545:Nat)+ -464+↑(t+545:Nat)=j-464 by omega,
        ←run_add,show 573+(t+545)=t+1118 by omega,run_add x t] at d
      exact d.trans (e _ (by omega))
    have k := u.gap v eq
    omega
  have d := Watch.present (p:=plan p) a
  rw [show 6021=t+(6021-t) by omega,run_add] at d
  have k := s.gap d (by omega)
  omega

def change (x : Row) (right : Bool) := Recurrent.toggle (run x 13677) (position right)
def changed (p : Schedule) (i : Nat) (q : State) (right : Bool) :=
  dest (p i) (flip right (pins q))

theorem single (x : Row) (right : Bool) (j : Int) :
    change x right j≠run x 13677 j ↔ j=position right := Recurrent.toggle_one _ _ _

theorem Ready.changed_pair (h : Ready p i x q) (right : Bool) :
    let z := change x right
    (run z 4 (-251)=run x 13681 (-251) ↔ right=true) ∧
    (run z 5 (-251)=run x 13682 (-251) ↔ right=false) := by
  have e := (h.pass.edit right).read
  have a := h.trace
  dsimp only [change]
  rw [e.1,e.2,a.2.2.1,a.2.2.2]
  cases right <;> simp [flip]

theorem Ready.replace (h : Ready p i x q) (right : Bool) :
    Ready p (i+1) (run (change x right) 6021) (changed p i q right) := by
  rw [Ready,Nat.mul_succ]
  exact (h.pass.edit right).send

theorem Ready.changed_report (h : Ready p i x q) (right : Bool) (t : Nat) :
    Watch.alarm.fires (run (change x right) t) ↔
      ∃ n,t=6021+19698*n ∧ state p (i+1) (changed p i q right) n=0 := by
  have a := h.replace right
  by_cases e : t<6021
  · exact iff_of_false ((h.pass.edit right).quiet (p:=p) (i:=i) a e)
      (by rintro ⟨n,hg,_⟩;omega)
  have f := a.report (t-6021)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at f
  rw [f]
  exact exists_congr fun _ => and_congr_left' (by omega)

theorem Ready.swap_changed (h : Ready p i x q) (g : p i=.both) (right : Bool) :
    let w := run x 19698
    let v := run (change x right) 6021
    pins (Pent.read w)=((pins q).2,(pins q).1) ∧
    pins (Pent.read v)=((flip right (pins q)).2,(flip right (pins q)).1) ∧
    Pent.read v≠Pent.read w := by
  have a := h.step.2.readout
  have e := (h.replace right).2.readout
  dsimp only
  rw [a,e,changed,g,rotate_pair,swap]
  refine ⟨rfl,rfl,?_⟩
  intro k
  have d := congrArg pins k
  rw [rotate_pair,swap] at d
  cases right <;> simp [flip] at d

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo
