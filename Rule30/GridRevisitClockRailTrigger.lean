import Rule30.GridRevisitClockRailWatch

/-!
Two literal neighboring inputs on the periodic background. Twenty-seven
ticks later a generated AND cell chooses the speed of the outgoing
front. The all-zero input leaves the idle background unchanged.
-/
namespace Rule30.Grid.Revisit.ClockRail.Trigger
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

def peel (w : Nat) := (w >>> 2) ^^^ ((w >>> 1) ||| w)
def decay (w : Nat) : Nat → Nat
  | 0 => w
  | t+1 => decay (peel w) t

def check (l w : Nat) : Trace → Bool
  | [] => true
  | q::t => decide (2≤l) && (readEnd (l-2) w == q) && check (l-2) (peel w) t

variable {x : Tape} {r l w n : Nat} {a b : Bool}

theorem next (h : Window x r (l+2) w.testBit) :
    Window (push x) (r+2) l (peel w).testBit := by
  intro i z
  rw [show r+2+i=r+i+2 by omega,push,peel,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight,show r+i+2=r+(2+i) by omega,
    show r+i+1=r+(1+i) by omega,h _ (by omega),h _ (by omega),h i (by omega)]

theorem center (t : Nat) (h : Window x r (l+2*t) w.testBit) :
    Window (steps x t) (r+2*t) l (decay w t).testBit := by
  induction t generalizing x r w with
  | zero => simpa [decay,steps]
  | succ t ih =>
    rw [show l+2*(t+1)=l+2*t+2 by omega] at h
    rw [show t+1=1+t by omega,steps_add,show 1+t=t+1 by omega,decay,
      show r+2*(t+1)=r+2+2*t by omega]
    exact ih (next h)

theorem follows {s : Trace} (h : Window x r l w.testBit) (e : check l w s=true) :
    Future x (r+l) s := by
  induction s generalizing x r l w with
  | nil => rfl
  | cons q t ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
    obtain ⟨⟨a,u⟩,g⟩ := e
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [Nat.add_comm 2] at h u g ⊢
    rw [Nat.add_sub_cancel] at u g
    rw [future_cons,emit h,u]
    exact ⟨rfl,by rw [show r+(i+2)=r+2+i by omega];exact ih (next h) g⟩

def seed (a b : Bool) := 0x74224126204d4ca267ca4f576+2^39*a.toNat+2^38*b.toNat
def core (a b : Bool) := decay (seed a b) 27
def on (a b d : Bool) := core a b ^^^ (if d=(a && b) then 0 else 2^14)
def cold := (pulse ++ pulse.take 12).reverse

theorem initial (a b : Bool) :
    check 102 (seed a b) cold=true ∧ (core a b).testBit 14=(a && b) := by
  cases a <;> cases b <;> decide +kernel

theorem flips (a b d : Bool) :
    ∀i : Fin 48,(on a b d).testBit i.val=if i.val=14 then d else (core a b).testBit i.val := by
  intro i
  rw [on,Nat.testBit_xor]
  have e := (initial a b).2
  by_cases z : i.val=14
  · rw [z,e,if_pos rfl]
    cases a <;> cases b <;> cases d <;> decide
  rw [if_neg z]
  split
  · simp
  rw [Nat.testBit_two_pow,decide_eq_false (Ne.symm z),Bool.xor_false]

theorem outgoing (a b d : Bool) (h : (a || b)=true) :
    check 48 (on a b d) (pulse.reverse ++ Turn.lead d)=true := by
  cases a <;> cases b <;> cases d <;> first | contradiction | decide +kernel

theorem periodic : fillTrace pulse Race.tail=Race.tail := by
  have d : Repeat.unscan pulse Race.tail=Race.tail := material 15 (by decide)
  conv => lhs;rhs;rw [←d]
  rw [Repeat.packed]

theorem idle_step (h : Window x r 102 (seed a b).testBit) (v : drop x (r+102)=idle 3) :
    drop (steps x 27) (r+102)=Race.tail := by
  have z := follows h (initial a b).1
  rw [Future,cold,List.reverse_reverse,show (pulse++pulse.take 12).reverse.length=27 by rfl] at z
  rw [Repeat.before,z,v,←show Repeat.unscan (pulse.take 12) Race.tail=idle 3 from
    material 12 (by decide),fill_append,Repeat.packed,periodic]

theorem split {u v : Trace} (h : Future x n (u++v)) :
    Future x n u ∧ Future (steps x u.length) n v := by
  rw [Future,List.length_append,steps_add,Nat.add_comm u.length,Profile.join,
    reverse_cancel,List.reverse_append] at h
  have z := List.append_inj h ((Counter.size _ _ _).trans List.length_reverse.symm)
  exact ⟨z.2,z.1⟩

theorem drive {d : Bool} (h : Window x r 48 (on a b d).testBit)
    (v : drop x (r+48)=Race.tail) (g : (a || b)=true) :
    Post (steps x 15) (r+48) 0 d := by
  obtain ⟨s,t⟩ := split (follows h (outgoing a b d g))
  rw [Future,List.reverse_reverse,show pulse.reverse.length=15 by rfl] at s
  refine ⟨by omega,⟨rfl,?_,rfl,t⟩,?_⟩
  · exact (At.take (a:=pulse.take 4) (b:=pulse.drop 4) (n:=r+48) s).1
  rw [Repeat.before,s,v,periodic]

end Rule30.Grid.Revisit.ClockRail.Trigger
