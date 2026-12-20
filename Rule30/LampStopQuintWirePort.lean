import Rule30.LampStopQuintWireCards

/-!
A single physical launch pad works for either incoming value. Its
42-tick output is a fresh 15-cell port consisting of one editable
instruction bit and the 14 sites of the retained register.
-/
namespace Rule30.LampStop.Quint.Wire
open HiddenTile (Strip)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 1600000

def port (j : Int) (b d : Bool) (y : Row) : Row := fun i =>
  if i<j-14 then y i else if i≤j then (pin b d).testBit (i-(j-14)).toNat else false

def shell (j : Int) (b o : Bool) (y : Row) :=
  plant j (initial (branch b)) (plant (j-4) (first b) (plant (j-8) (second b)
    (plate (j-12) b (port (j-16) b (b ^^ o) y))))

variable {x y : Row} {j : Int} {b d o : Bool}

theorem raw_port (h : Fits x j (port j b d y)) :
    Strip x (j-14) 15 (pin b d) := by
  intro i l
  rw [h _ (by omega),port,if_neg (by omega),if_pos (by omega),
    show (j-14+↑i-(j-14)).toNat=i by omega]

theorem control (h : Fits x j (port j b d y)) : x (j-14)=d := by
  have z := raw_port h 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at z
  exact z.trans (by cases b <;> cases d <;> decide +kernel)

theorem change (h : Fits x j (port j b d y)) (e : Bool) :
    Fits (put x (j-14) e) j (port j b e y) := by
  intro i l
  rw [put,h _ l,port,port]
  by_cases a : i<j-14
  · rw [if_neg (by omega),if_pos a,if_pos a]
  rw [if_neg a,if_neg a,if_pos l,if_pos l]
  have q : ∀b d e, ∀n : Fin 15,
      (if n.val=0 then e else (pin b d).testBit n.val)=(pin b e).testBit n.val := by
    decide +kernel
  simp only [show (i=j-14)=((i-(j-14)).toNat=0) by apply propext;omega]
  exact q b d e ⟨(i-(j-14)).toNat,by omega⟩

private theorem fourth (j : Int) (b o : Bool) (y : Row) (i : Int) (l : i<j-15) :
    plate j false (port (j-4) false (false ^^ o) y) i=
    plate j b (port (j-4) b (b ^^ o) y) i := by
  rw [plate,plate,if_pos l,if_pos l,Bool.false_xor]
  apply link (fourth_link b o) _ _ _ i (by omega)
  · rw [show j-3-↑(15:Nat)=j-4-14 by omega]
    exact raw_port (fun _ _ => rfl)
  · rw [show j-3-↑(15:Nat)=j-4-14 by omega]
    exact raw_port (fun _ _ => rfl)
  intro r z
  rw [port,port,if_pos (by omega),if_pos (by omega)]

private theorem third (j : Int) (b o : Bool) (y : Row) (i : Int) (l : i<j-13) :
    plant j (second false) (plate (j-4) false (port (j-4-4) false (false ^^ o) y)) i=
    plant j (second b) (plate (j-4) b (port (j-4-4) b (b ^^ o) y)) i := by
  rw [plant,plant,if_pos l,if_pos l]
  apply link (third_link b) _ _ _ i (by omega)
  · rw [show j-3-↑(16:Nat)=j-4-15 by omega]
    exact plate_sites (fun _ _ => rfl)
  · rw [show j-3-↑(16:Nat)=j-4-15 by omega]
    exact plate_sites (fun _ _ => rfl)
  exact fun r z => fourth _ _ _ _ r (by omega)

theorem same (j : Int) (b o : Bool) (y : Row) (i : Int) (l : i<j-13) :
    shell j false o y i=shell j b o y i := by
  rw [shell,shell]
  apply first_link b j _ _ (sites (fun _ _ => rfl)) (sites (fun _ _ => rfl)) _ _ l
  rw [show j-8=j-4-4 by omega]
  apply second_link b (j-4) _ _ (sites (fun _ _ => rfl)) (sites (fun _ _ => rfl))
  rw [show j-12=j-4-4-4 by omega,show j-16=j-4-4-4-4 by omega]
  exact third _ _ _ _

theorem launch (h : Fits x j (face j (branch b) (shell j false o y))) :
    Fits (run x 42) (j-16) (port (j-16) b (b ^^ o) y) := by
  have a : Fits x j (shell j b o y) := by
    intro i l
    rw [h _ l,face]
    split
    · rename_i z
      exact same _ _ _ _ _ z
    · rename_i z
      rw [shell,plant,if_neg z,if_pos l]
  rw [shell] at a
  have f := step (step a (valid _)) (first_valid _)
  rw [show j-4-4=j-8 by omega] at f
  have g := step f (second_valid _)
  rw [show j-8-4=j-12 by omega] at g
  have z := plate_step g
  rw [←run_add,←run_add,←run_add,show j-12-4=j-16 by omega] at z
  exact z

end Rule30.LampStop.Quint.Wire
