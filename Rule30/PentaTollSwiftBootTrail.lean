import Rule30.PentaTollSwiftBootTransfer

/-! If the finite transfer test distinguishes the two packets,
a path of physical disagreements starts in the packet and passes
through the unprotected east at the reset. The west, input tail and
all control bits are identical across the two starts. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Send
open EyeLatch (Trail)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

variable (s : Option Bool) (b : Bool) (w : List Bool)

theorem timed :
    let x := row s b w
    lights x=[b,b,b] ∧ run x 834100 220=test s b w ∧
    (∀r,r<3 → run x (834444+139074*r) 4=test s b w) ∧
    run x 903989 (-1)=test s b w := by
  have a := returned s b w
  dsimp only at a
  rw [restart,←run_add,←run_add] at a
  refine ⟨(sends (start s b w)).1,a.1,?_,a.2.2⟩
  intro r l
  have t := a.2.1 r l
  rw [←run_add,show 417222+length*(3+r)=834444+139074*r by unfold length;omega] at t
  exact t

theorem erased (i : Int) (l : i<8) :
    run (row s false w) 417222 i=run (row s true w) 417222 i :=
  EyeLatch.agreement (sends (start s false w)).2.2.2.2
    (sends (start s true w)).2.2.2.2 i l

theorem trail (h : test s false w≠test s true w) :
    let x := row s false w
    let y := row s true w
    ∃i z : Int,0≤i ∧ i<8 ∧ 8≤z ∧ z≤417098 ∧
      Trail x y i 417222 z ∧ Trail (run x 417222) (run y 417222) z 416878 220 := by
  let x := row s false w
  let y := row s true w
  have t (a : Bool) : run (run (row s a w) 417222) 416878 220=test s a w := by
    rw [←restart]
    exact (returned s a w).1
  have d : run (run x 417222) 416878 220≠run (run y 417222) 416878 220 :=
    fun c=>h ((t false).symm.trans (c.trans (t true)))
  obtain ⟨z,k,q⟩ := EyeLatch.follows d
  obtain ⟨i,g,r⟩ := EyeLatch.follows k
  have a : ¬(i<0 ∨ 8≤i) := fun f=>g (isolated s w _ f)
  have e : ¬z<8 := fun f=>k (erased s w _ f)
  have := EyeLatch.bounds q
  exact ⟨i,z,by omega,by omega,by omega,by omega,r,q⟩

theorem difference (i : Int) :
    row none false w i≠row none true w i ↔ i=2 ∨ i=4 ∨ i=6 := by
  by_cases l : i<0 ∨ 8≤i
  · constructor
    · intro d
      exact False.elim (d (isolated _ _ _ l))
    intro d
    omega
  have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [row,if_neg (by decide : ¬(0:Int)<0)] <;>
    simp <;> decide

end Rule30.Penta.Toll.Swift.Hold.Boot.Send
