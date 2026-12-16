import Rule30.DrumMirror
import Rule30.TwoFeedbackDense

/-! Finite 19-cell command strips and controlled 13-tick turns. A write
at tick eight to the cell six sites right of the register base leaves
every unread command intact. -/
namespace Rule30.DrumMirror.Rail
open EdgeTrain (put edit)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero translate)
open Routing.Op (Pins)
open Two.Feedback.Control.Dense (cmd safe shielded)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def code : List Nat → Row
  | [] => fun _ => false
  | q::qs => (cmd q).fill (code qs) (19*qs.length)

def Tape (x : Row) (qs : List Nat) := Pins x (19*qs.length) (code qs)

structure Held (x : Row) (qs : List Nat) (n z : Nat) : Prop where
  tape : Tape x qs
  data : Has x 0 n z

def prepare (qs : List Nat) (n z : Nat) (tail : Row) : Row := fun i =>
  if -(19*(qs.length:Int)) ≤ i ∧ i<0 then code qs i
  else if 0≤i ∧ i<n then z.testBit i.toNat else tail i

def change (y : Row) : Option Bool → Row
  | none => y
  | some b => put y 6 b

def move (x : Row) (b : Option Bool) : Row := fun i =>
  run (change (run x 8) b) 5 (i-6)

def plug (z : Nat) : Option Bool → Nat
  | none => z
  | some b => edit z 17 b

def bump (q z : Nat) (b : Option Bool) := evolve (plug (evolve (join 1 19 q z) 8) b) 5

variable {q n z : Nat} {x : Row} {qs ys : List Nat}

theorem prepared (qs : List Nat) (n z : Nat) (tail : Row) :
    Held (prepare qs n z tail) qs n z := by
  constructor
  · intro i l h
    rw [prepare,if_pos (by omega)]
  intro i h
  rw [prepare,if_neg (by omega),if_pos (by omega),Int.zero_add,
    show (i:Int).toNat=i by omega]

theorem move_none (x : Row) : move x none=frame x 1 := by
  funext i
  rw [move,change,frame,← run_add]
  rfl

theorem Tape.next (h : Tape x (q::qs)) (ok : safe q=true) :
    Has x (-19) 19 q ∧ Tape (frame x 1) qs := by
  unfold Tape at h
  rw [List.length_cons,show 19*(qs.length+1)=19+19*qs.length by omega,code] at h
  obtain ⟨r,s⟩ := Routing.Op.advance (n:=19*qs.length) (shielded ok) h
  refine ⟨r,?_⟩
  intro i lo hi
  have e := s i lo hi
  change run x 13 (i+13-19)=code qs i at e
  rw [show i+13-19=i-6 by omega] at e
  exact e

theorem Tape.write (h : Tape (frame x 1) qs) (b : Option Bool) :
    Tape (move x b) qs := by
  intro i l u
  refine Eq.trans ?_ (h i l u)
  rw [← move_none,move,move,change]
  apply light_cone
  intro j _ hi
  cases b with
  | none => rfl
  | some v => rw [change,put,if_neg (by omega)]

theorem Held.next (h : Held x (q::qs) n z) (ok : safe q=true) (r : 7≤n)
    (b : Option Bool) : Held (move x b) qs (n-7) (bump q z b) := by
  obtain ⟨p,s⟩ := h.tape.next ok
  refine ⟨s.write b,?_⟩
  have u := (p.append h.data).after (m:=n+3) 8 (by omega)
  have v : Has (change (run x 8) b) (-11) (n+3) (plug (evolve (join 1 19 q z) 8) b) := by
    cases b with
    | none => exact u
    | some v => exact DrumMirror.replace u 17 v
  have g := v.after (m:=n-7) 5 (by omega)
  intro i hi
  rw [bump,g i hi,move]
  congr 1
  omega

def go (x : Row) : List (Option Bool) → Row
  | [] => x
  | b::bs => go (move x b) bs

def simulate (z : Nat) : List Nat → List (Option Bool) → Nat
  | q::qs,b::bs => simulate (bump q z b) qs bs
  | _,_ => z

theorem Held.go (h : Held x (qs++ys) n z) (ok : qs.all safe=true) (r : 7*qs.length≤n)
    (bs : List (Option Bool)) (l : bs.length=qs.length) :
    Held (Rail.go x bs) ys (n-7*qs.length) (simulate z qs bs) := by
  induction qs generalizing x n z bs with
  | nil => cases bs <;> simp_all [Rail.go,simulate]
  | cons q qs ih =>
    cases bs with
    | nil => simp at l
    | cons b bs =>
      rw [List.all_cons,Bool.and_eq_true] at ok
      rw [List.length_cons] at r
      rw [List.length_cons,List.length_cons] at l
      rw [List.cons_append] at h
      rw [Rail.go,simulate,List.length_cons,show n-7*(qs.length+1)=n-7-7*qs.length by omega]
      exact ih (h.next ok.1 (by omega) b) ok.2 (by omega) bs (by omega)

theorem go_append (x : Row) (a b : List (Option Bool)) :
    go x (a++b)=go (go x a) b := by
  induction a generalizing x with
  | nil => rfl
  | cons k ks ih => rw [List.cons_append,go,ih];rfl

theorem go_none (x : Row) (k : Nat) : go x (List.replicate k none)=frame x k := by
  induction k generalizing x with
  | zero => rw [frame_zero];rfl
  | succ k ih =>
    rw [List.replicate_succ,go,move_none,ih,← frame_add,Nat.add_comm 1]

end Rule30.DrumMirror.Rail
