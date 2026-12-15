import Rule30.DoubleLiveRouteTripleEdit
import Rule30.DoubleLiveRouteGridEdit

/-!
One physical AND controls the next label. Reversing any one of its
three pins changes both subsequent positivity outputs and the halt
result through horizon 2, with a single elementary site edit.
-/
namespace Rule30.Two.Grid.Triple.Switch
open Ray (State)
open Double.Live

def machine (target : Ray.Label 2) : Program 2 := fun u v q =>
  if q.val=0 then (if u && v then .decX target 0 else .incX 0)
  else if q.val=1 then .halt else .decY 1 1

def start : State 2 := ⟨0,1,1⟩
def middle : State 2 := ⟨0,0,1⟩
def stop : State 2 := ⟨1,0,0⟩
def row := installed (machine 2) 2 start
def normal := column row
def test (pin : Pin) := edited row 51 pin

private theorem bits : ∀ (j : Fin 18) (d : Fin 4),
    (candidate (machine 0) 0 true true j.val d.val).out=
      if slot j.val d.val=51 then false else
        (candidate (machine 2) 0 true true j.val d.val).out := by
  simp only [candidate,bitAt,program,operands,Fork.width]
  decide +kernel

private theorem init : Position (machine 2) 2 1 1 0 start normal := prepare (machine 2) 2 start

private theorem valid : ∃ v, Fits row v :=
  ⟨_,encoded (load (machine 2) 2 0) (input 1 1)⟩

theorem single (pin : Pin) :
    normal 51=true ∧ test pin 51=false ∧ ∀ n, n≠51 → test pin n=normal n := by
  obtain ⟨_,g⟩ := valid
  have z : Packet (machine 2) 0 true true normal := init.packet (by decide)
  have w : normal 51=true := (z 11 (by rw [span,Fork.width];decide) 3 (by decide)).trans (by
    simp only [candidate,bitAt,program,operands,Fork.width];decide)
  exact ⟨w,g.disable pin w,fun _ l => g.other pin l⟩

theorem first (pin : Pin) : Packet (machine 0) 0 true true (test pin) := by
  intro j l d f
  have e := bits ⟨j,by rw [span,Fork.width] at l;exact l⟩ ⟨d,f⟩
  change (candidate (machine 0) 0 true true j d).out=_ at e
  rw [e]
  obtain ⟨_,g,u⟩ := single pin
  split
  · rename_i h
    change slot j d=51 at h
    rw [h,g]
  rename_i h
  change slot j d ≠ 51 at h
  rw [u _ h]
  exact (init.packet (by decide)) j l d f

theorem redirected (pin : Pin) :
    ∃ i j, Visit 2 (test pin) 1 i ∧ Visit 2 (test pin) 2 j ∧
      Position (machine 2) 2 1 1 1 middle (block 2 (test pin) i) ∧
      Position (machine 2) 2 1 1 2 start (block 2 (test pin) j) := by
  obtain ⟨i,d,g⟩ := changed (w:=machine 0) init (by decide) (first pin) rfl
    (single pin).2.2 (by decide) (by rw [length,span,Fork.width];decide)
  have a : Visit 2 (test pin) 1 i := by
    have u : Jump 2 (block 2 (test pin) 0) i := by rw [block_zero];exact d
    simpa only [Nat.zero_add] using Visit.more Visit.start u
  obtain ⟨k,e,w⟩ := g.advance (by decide)
  refine ⟨i,i+k,a,.more a e,g,?_⟩
  rw [block,Nat.mul_add,← drop_add]
  exact w

theorem no_halt (pin : Pin) : ¬sampled 2 (test pin) := by
  obtain ⟨i,j,u,v,e,g⟩ := redirected pin
  rintro ⟨t,n,r,b⟩
  have bound := v.limit g.last r
  rcases show t=0 ∨ t=1 ∨ t=2 by omega with rfl|rfl|rfl
  · rw [r.unique .start,block_zero] at b
    exact (by decide : machine 0 true true 0≠.halt) ((first pin).report.2.2.mp b)
  · rw [r.unique u] at b
    exact (by unfold done stopped;decide : ¬done (machine 2) middle)
      ((e.packet (by decide)).report.2.2.mp b)
  rw [r.unique v] at b
  exact (by unfold done stopped;decide : ¬done (machine 2) start) ((g.packet (by decide)).report.2.2.mp b)

theorem steering (pin : Pin) :
    sampled 2 normal ∧ ¬sampled 2 (test pin) ∧
    ∃ i j, Visit 2 normal 2 i ∧ Visit 2 (test pin) 2 j ∧
      Position (machine 2) 2 1 1 2 stop (block 2 normal i) ∧
      Position (machine 2) 2 1 1 2 start (block 2 (test pin) j) ∧
      ∀ k<3, field (block 2 normal i) k=decide (k=2) ∧
        field (block 2 (test pin) j) k=decide (k≠2) := by
  obtain ⟨i,r⟩ := returns (machine 2) 2 start (Nat.le_refl 2)
  obtain ⟨_,j,_,v,_,g⟩ := redirected pin
  have e : Position (machine 2) 2 1 1 2 stop (block 2 normal i) := r.reached.2
  have a := (e.packet (by decide)).report
  have b := (g.packet (by decide)).report
  have y : field (block 2 normal i) 2=true := a.2.2.mpr rfl
  have n : field (block 2 (test pin) j) 2=false := by
    apply Bool.eq_false_iff.mpr
    intro u
    exact (by unfold done stopped;decide : ¬done (machine 2) start) (b.2.2.mp u)
  refine ⟨⟨2,i,r,y⟩,no_halt pin,i,j,r,v,e,g,?_⟩
  intro k h
  rcases show k=0 ∨ k=1 ∨ k=2 by omega with rfl|rfl|rfl
  · exact ⟨a.1,b.1⟩
  · exact ⟨a.2.1,b.2.1⟩
  exact ⟨y,n⟩

end Rule30.Two.Grid.Triple.Switch
