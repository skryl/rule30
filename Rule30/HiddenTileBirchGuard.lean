import Rule30.HiddenTileBirchCheck

/-! A longer word extends the original detector by the seven
cells on its left. The alternating stripe blocks that word from
the instant of release. -/
namespace Rule30.HiddenTile.Birch
open Restart (Belt Bar edge gap backwards Matches)
open Ruler (frame)

def detector : Detector :=
  ⟨-2,List.ofFn (fun i : Fin 26 => tag.testBit i.val),
    by intro k
       have h := List.length_ofFn (f:=fun i : Fin 26 => tag.testBit i.val)
       rw [k] at h
       contradiction⟩

variable {x y : Row} {t n p z : Nat}

theorem fires : detector.fires x ↔ Strip x (-2) 26 tag := by
  simp only [Detector.fires,detector,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i l
    exact h ⟨i,by rw [List.length_ofFn];exact l⟩
  rintro h ⟨i,l⟩
  rw [List.length_ofFn] at l
  exact h i l

theorem blocked (h : x (-2)=true) : ¬detector.fires x := by
  intro e
  have u : x (-2)=false := fires.mp e 0 (by decide)
  exact Bool.false_ne_true (u.symm.trans h)

def ray (t : Nat) := edge 4800-↑t-4791
def Warm (y : Row) := ∃ z p,Strip y (-2) 4791 z ∧ verify z 4791 p=true

theorem conflict (v : Strip (frame x (t+gap 4800-n)) (ray t) 4800 p)
    (l : n≤4791) (f : detector.fires (run x (t+gap 4800-n))) :
    (p>>>n)%2^min 26 (4800-n)=tag%2^min 26 (4800-n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases g : i<min 26 (4800-n)
  · rw [decide_eq_true g,Bool.true_and,Bool.true_and,←v (n+i) (by omega),
      frame,show ray t+↑(n+i:Nat)+↑(t+gap 4800-n:Nat)= -2+↑i by unfold ray edge gap;omega]
    exact fires.mp f i (by omega)
  rw [decide_eq_false g,Bool.false_and,Bool.false_and]

set_option exponentiation.threshold 5000 in
theorem witness (h : Belt x t 4800)
    (a : Strip (frame x (t+gap 4800)) (ray t) 4791 z)
    (l : n≤4791) (ok : verify z n p=true) :
    Strip (frame x (t+gap 4800-n)) (ray t) 4791 p ∧
    ∀ s,t+gap 4800-n≤s → s<t+gap 4800 → ¬detector.fires (run x s) := by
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
    rw [show t+gap 4800-n=t+gap 4800-(n+1)+1 by unfold gap;omega] at f
    have w := h.clock (gap 4800-(n+1)) (by omega)
    rw [show t+(gap 4800-(n+1))=t+gap 4800-(n+1) by unfold gap;omega,
      show edge 4800-↑t=ray t+↑(4791:Nat) by unfold ray;omega,
      show Restart.tone 4800 (gap 4800-(n+1))=(p>>>4791)%512 by
        rw [r,Restart.tone];unfold edge gap
        split <;> split <;> first | rfl | omega] at w
    have v := backwards w f
    refine ⟨fun i hi => v i (by omega),?_⟩
    intro s lo hi
    by_cases e : t+gap 4800-n≤s
    · exact g s e hi
    rw [show s=t+gap 4800-(n+1) by omega]
    exact fun u => b (conflict v l u)

theorem belt (d : Bar x t (edge 4800) (-2)) : Belt x t 4800 :=
  ⟨fun i l u => d i l (by omega),fun i l u => d.move (by decide) 10 i l (by omega)⟩

theorem transition (d : Bar x t (edge 4800) (-2))
    (a : Matches (run x (t+gap 4800)) y 4800)
    (v : Warm y) (u : Nat) (l : u<gap 4800) :
    ¬detector.fires (run x (t+u)) := by
  by_cases early : u+4791≤gap 4800
  · exact blocked (d.move (by decide) u (-2) (by unfold edge;omega) (by decide))
  obtain ⟨z,p,f,g⟩ := v
  have w : Strip (frame x (t+gap 4800)) (ray t) 4791 z := by
    intro i hi
    rw [frame,show ray t+↑i+↑(t+gap 4800)= -2+↑i by unfold ray edge;omega,
      a _ (by omega)]
    exact f i hi
  exact (witness (belt d) w (Nat.le_refl _) g).2 (t+u) (by omega) (by omega)

end Rule30.HiddenTile.Birch
