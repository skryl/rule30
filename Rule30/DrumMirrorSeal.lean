import Rule30.DrumMirrorPump

/-! A long command may include the seven known cells immediately to
its east when computing the western inverse. This option requires a
matching seven-cell register at the time of use. Short commands use
the existing shield proof instead. -/
namespace Rule30.DrumMirror.Rail
open Packet Plan.Packed Recurrent
open Two.Feedback.Control.Dense (safe cmd)
set_option Elab.async false
set_option maxHeartbeats 3000000

def trusted (q : Nat) := decide (2^19 ≤ q) || safe q

def fits (q n a : Nat) := decide (q<2^19) || (decide (7≤n) && agree 7 a (q >>> 19))

variable {q n a : Nat} {x : Row} {qs : List Nat}

theorem fill_east (o : Routing.Op) (y : Row) (l : Nat) (i : Int) (hi : 0≤i) :
    o.fill y l i=o.bits.testBit (i+o.width).toNat := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [Routing.Op.fill,if_neg (by omega : i≠ -(l:Int)-1-o.width),ih]

theorem Held.front (h : Held x (q::qs) n a) (ok : trusted q=true) (g : fits q n a=true) :
    Has x (-19) 19 q ∧ Tape (frame x 1) qs := by
  by_cases l : q<2^19
  · rw [trusted,decide_eq_false (by omega : ¬2^19≤q),Bool.false_or] at ok
    exact h.tape.next ok
  rw [fits,decide_eq_false l,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at g
  have r := h.data.replace g.1 g.2
  have e := h.tape
  unfold Tape at e
  rw [List.length_cons,show 19*(qs.length+1)=19+19*qs.length by omega,code] at e
  obtain ⟨p,t⟩ := (cmd q).fills (code qs) (19*qs.length)
  constructor
  · intro j hj
    rw [e _ (by omega) (by omega)]
    exact p j hj
  intro i hi lo
  have y := t i hi lo
  change run ((cmd q).fill (code qs) (19*qs.length)) 13 (i+13-19)=_ at y
  rw [show i+13-19=i-6 by omega] at y
  refine Eq.trans ?_ y
  change run x 13 (i-6)=_
  apply light_cone
  intro j jl jh
  by_cases small : j<0
  · exact e j (by omega) small
  have d := r j.toNat (by omega)
  rw [Nat.testBit_shiftRight,show (0:Int)+↑j.toNat=j by omega] at d
  rw [fill_east _ _ _ _ (by omega),cmd,show (j+↑(19:Nat)).toNat=19+j.toNat by omega]
  exact d.symm

def Mark (x : Row) : Option Bool → Prop
  | none => True
  | some v => run x 8 6=v

def Source (x : Row) : List (Option Bool) → Prop
  | [] => True
  | b::bs => Mark x b ∧ Source (move x b) bs

theorem Mark.plain {b : Option Bool} (h : Mark x b) : move x b=frame x 1 := by
  cases b with
  | none => exact move_none _
  | some v =>
    have e : change (run x 8) (some v)=run x 8 := by
      funext i
      rw [change,EdgeTrain.put]
      split
      · subst i;exact Eq.symm h
      rfl
    rw [← move_none]
    funext i
    rw [move,e,move,change]

theorem Source.plain {bs : List (Option Bool)} (h : Source x bs) :
    go x bs=frame x bs.length := by
  induction bs generalizing x with
  | nil => rw [List.length_nil,frame_zero];rfl
  | cons b bs ih =>
    rw [Source] at h
    rw [go,ih h.2,h.1.plain,← frame_add,List.length_cons,Nat.add_comm 1]

end Rule30.DrumMirror.Rail
