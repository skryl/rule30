import Rule30.HiddenTileAlderCheck

/-! The alternating stripe excludes every spurious report after
the nine-tick gate closes and throughout reloading. -/
namespace Rule30.HiddenTile.Alder
open Restart (Belt Bar edge gap backwards Matches)
open Ruler (frame)

def detector : Detector :=
  ⟨-10,List.ofFn (fun i : Fin 13 => tag.testBit i.val),
    by intro k
       have h := List.length_ofFn (f:=fun i : Fin 13 => tag.testBit i.val)
       rw [k] at h
       contradiction⟩

variable {x y : Row} {t n p z : Nat}

theorem fires : detector.fires x ↔ Strip x (-10) 13 tag := by
  simp only [Detector.fires,detector,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i l
    exact h ⟨i,by rw [List.length_ofFn];exact l⟩
  rintro h ⟨i,l⟩
  rw [List.length_ofFn] at l
  exact h i l

theorem blocked (h : x (-4)=true) : ¬detector.fires x := by
  intro e
  have u : x (-4)=false := fires.mp e 6 (by decide)
  exact Bool.false_ne_true (u.symm.trans h)

def ray (t : Nat) := edge 5000-↑t-4999
def Warm (y : Row) := ∃ z p,Strip y (-10) 4999 z ∧ verify z 4999 p=true

theorem conflict (v : Strip (frame x (t+gap 5000-n)) (ray t) 5008 p)
    (l : n≤4999) (f : detector.fires (run x (t+gap 5000-n))) :
    (p>>>n)%2^min 13 (5008-n)=tag%2^min 13 (5008-n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases g : i<min 13 (5008-n)
  · rw [decide_eq_true g,Bool.true_and,Bool.true_and,←v (n+i) (by omega),
      frame,show ray t+↑(n+i:Nat)+↑(t+gap 5000-n:Nat)= -10+↑i by unfold ray edge gap;omega]
    exact fires.mp f i (by omega)
  rw [decide_eq_false g,Bool.false_and,Bool.false_and]

set_option exponentiation.threshold 5000 in
theorem witness (h : Belt x t 5000)
    (a : Strip (frame x (t+gap 5000)) (ray t) 4999 z)
    (l : n≤4999) (ok : verify z n p=true) :
    Strip (frame x (t+gap 5000-n)) (ray t) 4999 p ∧
    ∀ s,t+gap 5000-n≤s → s<t+gap 5000 → ¬detector.fires (run x s) := by
  induction n generalizing p with
  | zero =>
    rw [Nat.sub_zero]
    rw [verify,decide_eq_true_eq] at ok
    refine ⟨?_,fun _ _ _ => by omega⟩
    intro i hi
    rw [a i hi,←ok,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  | succ n ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨r,b⟩,c⟩ := ok
    obtain ⟨f,g⟩ := ih (by omega) c
    rw [show t+gap 5000-n=t+gap 5000-(n+1)+1 by unfold gap;omega] at f
    have w := h.clock (gap 5000-(n+1)) (by omega)
    rw [show t+(gap 5000-(n+1))=t+gap 5000-(n+1) by unfold gap;omega,
      show edge 5000-↑t=ray t+↑(4999:Nat) by unfold ray;omega,
      show Restart.tone 5000 (gap 5000-(n+1))=(p>>>4999)%512 by
        rw [r,Restart.tone];unfold edge gap
        split <;> split <;> first | rfl | omega] at w
    have v := backwards w f
    refine ⟨fun i hi => v i (by omega),?_⟩
    intro s lo hi
    by_cases e : t+gap 5000-n≤s
    · exact g s e hi
    rw [show s=t+gap 5000-(n+1) by omega]
    exact fun u => b (conflict v l u)

theorem belt (d : Bar x t (edge 5000) (-6)) : Belt x t 5000 :=
  by
  have g := (d.grow (by decide) (by unfold edge gap;omega)).move (by decide) 1
  exact ⟨fun i l u => d i l (by omega),fun i l u => g i (by omega) (by omega)⟩

theorem transition (d : Bar x t (edge 5000) (-6))
    (a : Matches (run x (t+gap 5000)) y 5000)
    (v : Warm y) (u : Nat) (lo : 9≤u) (l : u<gap 5000) :
    ¬detector.fires (run x (t+u)) := by
  by_cases early : u+4999≤gap 5000
  · have g := (d.grow (by decide) (by unfold edge gap;omega)).move (by decide) (u-9)
    rw [show t+9+(u-9)=t+u by omega] at g
    exact blocked (g (-4) (by unfold edge;omega) (by decide))
  obtain ⟨z,p,f,g⟩ := v
  have w : Strip (frame x (t+gap 5000)) (ray t) 4999 z := by
    intro i hi
    rw [frame,show ray t+↑i+↑(t+gap 5000)= -10+↑i by unfold ray edge;omega,
      a _ (by omega)]
    exact f i hi
  exact (witness (belt d) w (Nat.le_refl _) g).2 (t+u) (by omega) (by omega)

end Rule30.HiddenTile.Alder
