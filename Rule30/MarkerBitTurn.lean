import Rule30.MarkerJourney

/-!
A different turnaround script for a single-bit perturbation. Seven
left shifts are interleaved with twenty-six updates.
-/
namespace Rule30.Marker.Bit
open Motion ReturnMemory
open Center Center.Cycle Center.Masks
open FastReturn (Agree)

def stages : List Script := [words 13 5629 0, words 1 0 0, words 3 7 0, words 5 27 0,
  words 1 0 0,words 1 1 0,words 1 1 0]

def load (z : Tape) : List Script → Tape
  | [] => code z (words 1 1 0)
  | s::u => code (push false (load z u)) s

def target (v : Nat) : List Script → Nat
  | [] => scan 13 v (words 1 1 0)
  | s::u => scan 13 (pin false (target v u)) s

def cost : List Script → Nat
  | [] => 1
  | s::u => s.length+cost u

variable {x y : Row} {b : Bool} {z : Tape} {v : Nat} {j : Int} {u : List Script}

private theorem exec (l : Left x j (load z u)) (m : Member x j 13 (target v u)) :
    Left (run x (cost u)) (j-u.length) z ∧ Member (run x (cost u)) (j-u.length) 13 v := by
  induction u generalizing x j with
  | nil =>
    rw [List.length_nil,Int.natCast_zero,Int.sub_zero]
    exact l.execute (by decide : 0<13) m
  | cons s u ih =>
    rw [load] at l
    rw [target] at m
    obtain ⟨a,p⟩ := l.execute (by decide : 0<13) m
    rw [cost,List.length_cons,run_add,show j-↑(u.length+1:Nat)=j-1-u.length by omega]
    exact ih a.drop (a.unshift p)

def constant := 0xeb528b63

set_option maxRecDepth 70000
set_option maxHeartbeats 30000000

private theorem check : ∀ b : Bool,
    outgoing b &&& target (incoming (!b)) stages=outgoing b := by decide +kernel

theorem bend (h : Out x j b) (l : Left x j (load z stages)) :
    Left (run x 26) (j-7) z ∧ In (run x 26) (j-7) (!b) :=
  exec l (restrict h (check b))

private theorem prefixEq : ∀ i : Fin 33, load (fun _ => false) stages i.val=
    constant.testBit i.val := by decide +kernel

private theorem common (z : Tape) (u : List Script) :
    Agree (load z u) (load (fun _ => false) u) (cost u+u.length) := by
  induction u with
  | nil =>
    have e : Agree z (fun _ => false) 0 := by intro i hi;omega
    exact e.code_of (words 1 1 0)
  | cons s u ih =>
    rw [load,load,cost,List.length_cons,show s.length+cost u+(u.length+1)=
      cost u+u.length+[false].length+s.length by simp;omega]
    exact (ih.place_of [false]).code_of s

theorem bits (z : Tape) (i : Nat) (hi : i<33) :
    load z stages i=constant.testBit i :=
  (common z stages _ hi).trans (prefixEq ⟨i,hi⟩)

theorem invert (h : Out x j b) (p : ∀ i : Nat, i<33 → x (j-i)=constant.testBit i) :
    In (run x 26) (j-7) (!b) := by
  let z : Tape := fun _ => false
  let y := replace x j (load z stages)
  have e : Out y j b := by
    rw [Out,Member,(unchanged x j _).word_eq _ (by omega)]
    exact h
  have a : Same x y (j-33) := by
    intro i hi
    by_cases gt : j<i
    · exact (unchanged x j _ i gt).symm
    rw [show y=replace x j (load z stages) by rfl,replace,if_pos (by omega),
      bits _ _ (by omega),←p _ (by omega),show j-↑(j-i).toNat=i by omega]
  rw [In,Member,(a.later _).word_eq _ (by omega)]
  exact (bend e (installed x j _)).2

end Rule30.Marker.Bit
