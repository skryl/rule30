import Rule30.QueueDialPinRoveEcho

/-! A pair of adjacent sensors walks west to the first raw one. Both look outside the comparison cone, so the reader needs no second orbit or reference sequence. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Rove
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def offset (z i : Nat) : Int := -1-2*↑z-↑i

def look (z : Nat) (x : Row) (i : Nat) := frame x (i/2) (offset z i)

def caught (z : Nat) (x : Row) (i : Nat) :=
  (∀m<i, look z x m=false) ∧ look z x i=true

theorem world (z : Nat) (x : Row) (t m : Nat) :
    look z (frame x t) m=run x (t+m/2) (↑t-1-2*↑z-↑(m/2:Nat)-↑(m%2:Nat)) := by
  rw [look,←Ruler.add,frame,offset]
  congr 1;omega

theorem dark (z i : Nat) : frame single (i/2) (offset z i)=false :=
  (west _).2 _ (by unfold offset;omega)

theorem reaches {p : Int} {x : Row} {i z : Nat} (h : Rightmost x single p)
    (e : offset z i=p) : caught z x i := by
  constructor
  · intro k l
    rw [look,(Ruler.front h _).2 _ (by unfold offset at *;omega),dark]
  rw [look,e]
  have d := dark z i
  rw [e] at d
  rw [Bool.eq_not_of_ne (Ruler.front h _).1,d]
  rfl

theorem only {z i m : Nat} {x : Row} (h : caught z x i) (k : caught z x m) : i=m := by
  rcases Nat.lt_trichotomy i m with a|a|a
  · have f := k.1 i a;rw [h.2] at f;contradiction
  · exact a
  have f := h.1 m a;rw [k.2] at f;contradiction

def target (j : Nat) (v : Word) := (-1-line j v).toNat

theorem limit (j : Nat) (v : Word) : target j v<16*2^j := by
  have g := (Odometer.first_spec (clock.delta (level j v)) (clock.B (level j v))).1
  change clock.distance (level j v)≤2*2^(level j v) at g
  have a := Nat.pow_le_pow_right (by decide : 0<2) (bracket j v).2
  rw [Nat.pow_add] at a
  rw [target,line,Clock.tap,show clock.d=0 from rfl]
  have := Nat.two_pow_pos j
  omega

theorem increasing (j : Nat) (u v : Word) : target j u<target (j+3) v := by
  have a := (base (level j u)).1
  have g := clock.decreasing (Nat.lt_of_le_of_lt (bracket j u).2 (bracket (j+3) v).1)
  unfold target line
  omega

theorem search {j z : Nat} {v : Word} (h : 2*z≤target j v) (i : Nat) :
    caught z (frame single (launch j v)) i ↔ i=target j v-2*z := by
  have a : line j v<0 := (base _).1
  have e : offset z (target j v-2*z)=line j v := by
    unfold target at *;unfold offset;omega
  have g := reaches (found j v) e
  exact ⟨fun y => only y g,fun y => y.symm ▸ g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Rove
