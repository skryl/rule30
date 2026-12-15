import Rule30.TwoSixValvePipeWire

/-!
For a legal letter the first true pulse reports precisely the
usual physical write. There is one bit of acceptance information
per stage. No independent return counter is needed.
-/
namespace Rule30.Two.Six.Valve.Pipe
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)
open Log (Holds address)

structure Armed (s : Board) (r : Tape) (o : Nat) (w : List Nat) (a : Nat) : Prop where
  good : Calibrated s
  tape : Holds (s.after a) o w
  lock : Locked s r (address o w.length) a
  pos : 0<address o w.length

def First (s : Board) (r : Tape) (i d b k : Nat) :=
  hit s r i d b k=true ∧ ∀ n<k, hit s r i d b n=false

def arrival (s : Board) (o a d : Nat) := a+Log.delay (s.after a) o d

variable {s : Board} {r : Tape} {o a b i d k : Nat} {w : List Nat}

theorem at_row (s : Board) (o a d : Nat) :
    s.after (arrival s o a d)=Log.write (s.after a) o d := by
  rw [arrival,Log.write,Log.after_add]

theorem agree_iff (h : Calibrated s) (t i d : Nat) :
    agree i d (input s t)=true ↔ ∀ j<6, (s.after t).read (i+j)=Log.target d j := by
  simp only [agree,decide_eq_true_eq,read h]
  exact ⟨fun f j l => f ⟨j,l⟩,fun g j => g _ j.isLt⟩

theorem Armed.locked (h : Armed s r o w a) (d : Nat) :
    Locked s r (address o w.length) (arrival s o a d) := by
  apply stable h.good h.lock
  rw [Log.delay,h.tape.limit]
  exact Nat.dvd_mul_right _ _

theorem Armed.reached (h : Armed s r o w a) (d : Nat) :
    agree (address o w.length) d (input s (arrival s o a d))=true := by
  rw [agree_iff h.good]
  intro j l
  rw [at_row,Log.write,Log.delay,h.tape.limit]
  exact (Log.responses h.tape.good _ _).2 _ l

theorem Armed.wait (h : Armed s r o w a) (l : d<7) :
    a+2^(address o w.length)≤arrival s o a d := by
  have t : 2^address o w.length ∣ Log.delay (s.after a) o d := by
    rw [Log.delay,h.tape.limit]
    exact Nat.dvd_mul_right _ _
  exact Nat.add_le_add_left (Nat.le_of_dvd (h.tape.cost l).1 t) _

theorem Armed.earliest (h : Armed s r o w a) (l : a≤b)
    (g : agree (address o w.length) d (input s b)=true)
    (p : Locked s r (address o w.length) b) : arrival s o a d≤b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨v,rfl⟩ := (aligned h.good h.lock k).mp p
  rw [agree_iff h.good] at g
  simp only [←Log.after_add] at g
  have f := Log.earliest h.tape.good g
  rw [arrival,Log.delay,h.tape.limit]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ f) _

theorem Armed.first (h : Armed s r o w a) (l : d<7) (x : a≤b)
    (y : b≤a+2^address o w.length) :
    First s r (address o w.length) d b (arrival s o a d-b+address o w.length) := by
  have g := h.wait l
  constructor
  · rw [trial h.pos,Nat.add_sub_of_le (by omega)]
    exact ⟨h.reached d,h.locked d⟩
  intro n t
  by_cases e : n<address o w.length
  · exact cold e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [Nat.add_comm]
  by_cases u : hit s r (address o w.length) d b (k+address o w.length)=true
  · obtain ⟨v,w⟩ := (trial h.pos k).mp u
    have := h.earliest (by omega) v w
    omega
  exact Bool.eq_false_iff.mpr u

theorem Armed.more (h : Armed s r o w a) (l : d<7) :
    let t := arrival s o a d
    Armed s (extend s r (address o w.length) t) o (w++[d]) t := by
  dsimp only
  have x : address o (w++[d]).length=address o w.length+3 := by
    simp only [address,List.length_append,List.length_singleton];omega
  refine ⟨h.good,?_,?_,by omega⟩
  · rw [at_row]
    exact h.tape.write l
  rw [x]
  exact extended (h.locked d)

end Rule30.Two.Six.Valve.Pipe
