import Rule30.DoubleTapeProbeMount

/-! A single finite command can be read at *every* visit, without
choosing an observation date. Increase the distance unit by 2^w
for w additional lower cells. The probe emitter and the command
then recur on all visits, up to and including the true zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance
open Ruler Routing.Op
set_option Elab.async false

def count (w n : Nat) := 2^w*n
def time (w n : Nat) := duration (count w n)
def Ready (x : Row) (w : Nat) (p : Bool) (n : Nat) (y : Row) :=
  Stored x p (count w n) ∧ Pins (shift x (-2)) w y

def place (w : Nat) (p : Bool) (n : Nat) (y : Row) : Row :=
  row (fun j => if -2-↑w≤j then y (j+2) else false) p (count w n)

variable {x y : Row} {w n i : Nat} {p : Bool}

theorem time.pos (w : Nat) : 0<time w 1 := by
  unfold time duration count
  exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))

theorem time.steps (w n : Nat) : time w n=time w 1*n := by
  simp only [time,duration,count,Nat.mul_one,Nat.mul_assoc]

theorem place.ready (w : Nat) (p : Bool) (n : Nat) (y : Row) :
    Ready (place w p n y) w p n y := by
  refine ⟨row.stored ..,?_⟩
  intro j lo hi
  rw [shift,place,row,if_pos (by omega),if_pos (by omega),show j+ -2+2=j by omega]

theorem place.blank (w : Nat) (p : Bool) (n : Nat) (y : Row) (j : Int) (lt : j< -2-↑w) :
    place w p n y j=false := by
  rw [place,row,if_pos (by omega),if_neg (by omega)]

theorem place.single (w : Nat) (n : Nat) (y : Row) (j : Int) :
    place w false n y j≠place w true n y j ↔ j=10 := row.single ..

theorem place.shared (w : Nat) (p : Bool) (n m : Nat) (y : Row) (j : Int)
    (a : j≠index (count w n)) (b : j≠index (count w m)) :
    place w p n y j=place w p m y j := by
  by_cases hi : 11≤j
  · rw [place,place,row.tail _ _ _ _ hi,row.tail _ _ _ _ hi,
      decide_eq_false a,decide_eq_false b]
  simp only [place,row,if_pos (by omega : j<11)]

theorem Stored.recover (h : Stored x p n) : Returns (clearEast x) (-2) 64640 := by
  have eq (j : Int) (lo : -2≤j) : clearEast x j=seed p j := by
    rw [clearEast,seed]
    split
    · have f := h.1 (j+2).toNat (by omega)
      rwa [show (-2:Int)+↑(j+2).toNat=j by omega] at f
    rfl
  intro j lo
  rw [Ruler.same eq _ _ lo,eq _ lo]
  exact seed.recover p 1 _ lo

theorem Ready.restored (h : Ready x w p n y) (le : i≤n) (j : Int)
    (a : -2-↑w≤j) (b : j<11) : frame x (time w i) j=x j := by
  have l : count w i≤count w n := Nat.mul_le_mul_left _ le
  have e := (h.1.recover.deep w).repeatAt i 0 j a
  rw [Ruler.origin,Nat.add_zero,Nat.mul_assoc] at e
  change frame (clearEast x) (duration (count w i)) j=_ at e
  rw [time,h.1.west l _ (Nat.le_refl _) _ b,e,clearEast,if_pos b]

theorem Ready.advance (h : Ready x w p n y) (le : i≤n) :
    Ready (frame x (time w i)) w p (n-i) y := by
  have l : count w i≤count w n := Nat.mul_le_mul_left _ le
  have r := h.1.advance l
  rw [show count w n-count w i=count w (n-i) by unfold count;rw [Nat.mul_sub]] at r
  refine ⟨r,?_⟩
  intro j lo hi
  rw [shift,h.restored le _ (by omega) (by omega)]
  exact h.2 _ lo hi

theorem Ready.sample (h : Ready x w p n y) (le : i≤n) :
    sample (frame x (time w i))=(p ^^ decide (i=n)) := by
  have a := (h.advance le).1.probe.2
  have pos : 0<2^w := Nat.pow_pos (by decide)
  have e : count w (n-i)=0 ↔ i=n := by
    rw [count,Nat.mul_eq_zero]
    omega
  simpa only [e] using a

theorem Ready.gate (h : Ready x w p n (make y)) (le : i≤n) (room : 404≤w) :
    let z := frame x (time w i)
    run x (time w i+11) ↑(time w i+11:Nat)=(p ^^ decide (i=n)) ∧
    Mode (run z 404) (state (p ^^ decide (i=n))) := by
  have b := h.advance le
  have e := h.sample le
  refine ⟨?_,?_⟩
  · change frame (frame x (time w i)) 11 0=_ at e
    rwa [←Ruler.add,frame,Int.zero_add] at e
  have d : Drive (frame x (time w i)) := by
    intro j lo hi
    have r := b.2 (j+2) (by omega) (by omega)
    rw [shift,show j+2+ -2=j by omega,make] at r
    split at r
    · have v := (base.full y).1 (j+406).toNat (by omega)
      rw [stockWord,Rule30.Plan.Packed.pack_bit,decide_eq_true (by omega),Bool.true_and,
        show (-404:Int)+↑(j+406).toNat=j+2 by omega,
        show (-406:Int)+↑(j+406).toNat=j by omega] at v
      rw [if_pos (by omega),r,v]
    rw [if_neg (by omega),r,show j+2+19=j+21 by omega]
  have f := (d.arrive (q:=false) b.1.probe.1).next
  rwa [e] at f

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance
