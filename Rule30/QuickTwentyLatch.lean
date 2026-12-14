import Rule30.QuickTwentyTwelve

/-!
Six stationary words mark a cell that carries the first NAND result
before it splits into two copies. The patterns use the same left
extent. Three have six payload bits and three have three.
-/
namespace Rule30.Quick.Twenty
open Decade (packed)

abbrev Index := Fin 6
def stage (i : Index) := if i.val<3 then 4 else if i.val=3 then 5 else 7
def width (i : Index) := if i.val<3 then 6 else 3
def bits (i : Index) : Nat := match i.val with
  | 0 => 15 | 1 => 23 | 2 => 55 | 3 => 6 | 4 => 0 | _ => 2
def value (i : Index) := (bits i).testBit 1

theorem bounds : ∀ i : Index,
    4≤stage i ∧ stage i≤7 ∧ 2≤width i ∧ width i+stage i≤10 ∧ bits i<2^width i :=
  by decide

def stamp (i : Index) (j : Fin (15+width i)) :=
  if j.val<15 then ground (stage i) (14-j.val) else (bits i).testBit (j.val-15)

def latch (i : Index) : Detector :=
  ⟨-14,List.ofFn (stamp i),by
    intro h
    have t := congrArg List.length h
    rw [List.length_ofFn,List.length_nil] at t
    omega⟩

theorem wide {u : Row} (i : Index) :
    (latch i).fires u ↔
      (∀ j : Fin 15, u (-↑j.val)=ground (stage i) j.val) ∧
      ∀ j : Fin (width i), u (1+↑j.val)=(bits i).testBit j.val := by
  unfold Detector.fires latch
  simp only [List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  constructor
  · intro h
    constructor
    · intro j
      have a := h ⟨14-j.val,by rw [List.length_ofFn];omega⟩
      simp only [stamp,if_pos (show 14-j.val<15 by omega),
        show (-14:Int)+↑(14-j.val) = -↑j.val by omega,
        show 14-(14-j.val)=j.val by omega] at a
      exact a
    intro j
    have a := h ⟨15+j.val,by rw [List.length_ofFn];omega⟩
    simp only [stamp,if_neg (show ¬15+j.val<15 by omega),
      show (-14:Int)+↑(15+j.val) = 1+↑j.val by omega,
      show 15+j.val-15=j.val by omega] at a
    exact a
  rintro ⟨w,e⟩ j
  have t := j.isLt
  have t1 : (List.ofFn (stamp i)).length=15+width i := List.length_ofFn
  change u (-14+↑j.val)=if j.val<15 then ground (stage i) (14-j.val) else (bits i).testBit (j.val-15)
  split
  · rw [show (-14:Int)+↑j.val = -↑(14-j.val) by omega]
    exact w ⟨_,by omega⟩
  rw [show (-14:Int)+↑j.val=1+↑(j.val-15) by omega]
  exact e ⟨_,by omega⟩

theorem payload {i : Index} {u : Row} (h : (latch i).fires u) : u 2=value i :=
  (wide i |>.mp h).2 ⟨1,by have := bounds i;omega⟩

theorem equal_mod {x y n : Nat} (q : Agree x y n) : x%2^n=y%2^n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases a : j<n
  · rw [q j a]
  simp [a]

private theorem shape (i : Index) (d x : Nat) (l : d<20) :
    (latch i).fires (packed (ground d) x) ↔
    d=stage i ∧ x%2^width i=bits i := by
  have a : ∀ j : Fin 20, ∀ m : Index,
      (∀ k : Fin 15, ground j.val k.val=ground (stage m) k.val) ↔ j.val=stage m :=
    by decide +kernel
  have e := a ⟨d,l⟩ i
  dsimp only at e
  rw [wide]
  simp only [Decade.west,Decade.east,e]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact (equal_mod (n:=width i) (x:=x) (y:=bits i)
      (fun j hj => h ⟨j,hj⟩)).trans (Nat.mod_eq_of_lt (bounds i).2.2.2.2)
  intro h j
  rw [←h,Nat.testBit_mod_two_pow,decide_eq_true j.isLt,Bool.true_and]

theorem marked {x : Nat} (h : Ready x) (t : Nat) (i : Index) :
    (latch i).fires (run (row x) t) ↔ t%20=stage i ∧
    word (round x (t/20)) (stage i)%2^width i=bits i := by
  rw [phase h,shape _ _ _ (by omega)]
  exact and_congr_right fun e => by rw [e]

end Rule30.Quick.Twenty
