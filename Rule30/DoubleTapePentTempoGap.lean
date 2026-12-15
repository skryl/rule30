import Rule30.DoubleTapePentTempo
import Rule30.DoubleTapePentFlashGap

/-!
Clashes after lane formation. Advancing at most ten ticks
reveals an off-stock cell of the next marker. Only two phases
can avoid both this test and the current stock test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tempo
open Ruler Routing.Op Watch Flash
set_option Elab.async false

variable {x y : Row} {q r : State} {k m t u z : Nat} {d p : Int}

private theorem project_lane (a : Lane .right (frame x z) z p) (b : Burst y r)
    (c : Clash x y t d) (s : (10*(t:Int)+d)%101=0) (l : z=t+u)
    (low : -900 ≤ p+3+(t:Int)-d) (upper : p+3+(t:Int)-d+2*u < -61) : False := by
  let w := p+3+(t:Int)-d
  have shift_eq : ∀ j≥(-900:Int),shift (run x t) d j=y j := c
  have v := Ruler.same shift_eq u w low
  rw [move,shift,frame,←run_add,←l,show w+d+↑u=p+3+↑z by dsimp [w];omega] at v
  have crest : frame x z (p+3)=false := a.2.1.1 3 (by change _<5;decide)
  change frame x z (p+3)=frame y u w at v
  have plain : frame y u w=frame (stock 0) u w :=
    light_cone (fun _ _ _ => b.west _ (by dsimp [w] at *;omega))
  have phase_eq : (95+p+11*z)%101=90 := a.1
  rw [crest,plain,phase,Nat.zero_add,stock,bit.same (j:=93) (by dsimp [w];omega)] at v
  exact absurd v (by decide)

private theorem middle (a : Lane .right (frame x z) z p) (b : Burst y r)
    (c : Clash x y t d) (s : (10*(t:Int)+d)%101=0) (l : z+u=t) (hi : u<10)
    (lo : -76+2*u ≤ p+(t:Int)-d) (h : p+(t:Int)-d ≤ -50) : False := by
  have phase_eq : (95+p+11*z)%101=90 := a.1
  have g : (p+(t:Int)-d+5-11*u)%101=0 := by omega
  have k : (p+(t:Int)-d+5-11*u)/101= -1 := by omega
  have e : (u=4 ∧ p+(t:Int)-d= -62) ∨ (u=5 ∧ p+(t:Int)-d= -51) := by omega
  obtain ⟨v,w⟩ := contact a
  rcases e with ⟨rfl,h⟩|⟨rfl,h⟩
  · rw [←Ruler.add,l,frame,show p-1+↑t= -63+d by omega,c _ (by omega),b.west _ (by omega)] at v
    exact absurd v (by decide)
  rw [←Ruler.add,l,frame,show p-6+↑t= -57+d by omega,c _ (by omega),b.flag] at w
  contradiction

theorem distinct (a : Strong x q) (b : Strong y r) (c : Clash x y t d)
    (lo : -240≤d) (hi : d≤240) (e : d%6=0) (ne : d≠0) : False := by
  have s := align a.toBurst b.toBurst c hi
  have bound := bounds q
  by_cases lt : t<wait q
  · by_cases upper : -810+(place q:Int)+3+t-d+2*(wait q-t:Nat)< -61
    · exact project_lane a.lane b.toBurst c s (u:=wait q-t) (by omega) (by omega) upper
    exact early a b c lo hi e ne s lt (by omega)
  let n := (t-wait q)/10
  let u := (t-wait q)%10
  let z := wait q+10*n
  let p := -810+(place q:Int)-9*n
  have v := (a.lane.right n).1
  rw [←Ruler.add] at v
  change Lane .right (frame x z) z p at v
  have l : z+u=t := by dsimp [z,n,u];omega
  have hi : u<10 := by dsimp [u];omega
  by_cases h : p+(t:Int)-d ≤ -50
  · by_cases g : -76+2*u ≤ p+(t:Int)-d
    · exact middle v b.toBurst c s l hi g h
    have next := (v.right 1).1
    rw [←Ruler.add] at next
    apply project_lane next b.toBurst c s (u:=10-u)
    · omega
    · dsimp [p,n];omega
    omega
  have w := clipped a.toBurst (t:=t) (j:= -57+d) (by omega) (by dsimp [p,n] at h;omega)
  rw [c _ (by omega),b.flag,stock,bit.same (j:=95-57) (by omega)] at w
  exact absurd w (by decide)

theorem separate (a : Seen k x q) (b : Seen m (run x t) r)
    (lo : k≤40) (hi : m≤40) (e : k≠m) (l : t+6*m≤6*k+4379) : False := by
  obtain ⟨v,h,f⟩ := a.view
  have d : -240≤(drift k:Int)-drift m ∧ (drift k:Int)-drift m≤240 ∧
      ((drift k:Int)-drift m)%6=0 ∧ (drift k:Int)-drift m≠0 := by
    unfold drift;omega
  by_cases g : t+6*m≤6*k+3540
  · obtain ⟨w,b',c⟩ := b.view
    refine distinct (t:=t) h b' ?_ d.1 d.2.1 d.2.2.1 d.2.2.2
    intro j low
    rw [←c _ (by omega),←project f (by unfold drift;omega)]
    congr 1
    omega
  apply b.not_stock (95+(-61+(drift k:Int)-drift m-t)+11*t)
  intro i
  have u := bounds q
  rw [show -61+↑i.val-↑(drift m)= -61+↑i.val+↑(drift k)-↑(drift m)-↑(drift k) by omega,
    project f (by unfold drift;omega),clipped h.toBurst (by omega) (by omega),stock]
  exact bit.same (by omega)

theorem quiet (a : Seen k (run x t) q) (low : k≤40) (high : m≤40) (e : k≠m)
    (lo : t+6*k≤u+6*m+4379) (hi : u+6*m≤t+6*k+4379) :
    ¬(alarm m r).fires (run x u) := by
  rw [fires]
  intro b
  by_cases l : t≤u
  · have g : Seen m (run (run x t) (u-t)) r := by
      rw [←run_add,Nat.add_sub_of_le l]
      exact b
    exact separate a g low high e (by omega)
  have g : Seen k (run (run x u) (t-u)) q := by
    rw [←run_add,Nat.add_sub_of_le (by omega)]
    exact a
  exact separate b g high low (Ne.symm e) (by omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tempo
