import Rule30.BobbinLogicTailBoundaryBalanceSignal

/-! Two legal meter keys realize each packet weight. The first spin
is canceled except in stage one. Two equal spins then toggle 00 and
11, so the pair supplies the alternate-low subtraction internally. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort.Balance
open Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair
open Relay.Shadow.Control (drop)
open RingScan (steps steps_add)
set_option Elab.async false
set_option maxHeartbeats 2500000

def pair (s : Token) : Bits := (s.odd,s.odd)

def lead (i : PC) (p : Digit) (b : Bool) : Meter.Key :=
  ⟨false,fun a => ⟨min 2 (weight i p a.1 b),by omega⟩⟩
def back (i : PC) (b : Bool) : Meter.Key :=
  ⟨decide (i≠1),fun _ => if i=1 ∧ b=true then 2 else 1⟩

def word (i : PC) (p : Digit) (b : Bool) (s : RingScan.Tape) :=
  (lead i p b).load ((back i b).load s)

theorem keys (i : PC) (s : Token) (b : Bool) (h : 0<s.count) :
    let a := lead i s.pos b
    let c := back i b
    a.ok (pair s) s.count ∧
    c.ok (a.move (pair s)) (a.update (pair s) s.count) ∧
    c.update (a.move (pair s)) (a.update (pair s) s.count)=(move i s b).count ∧
    c.move (a.move (pair s))=pair (move i s b) := by
  dsimp only
  have e : ∀j : PC,∀p : Digit,∀o t : Bool,
      ((lead j p t).select (o,o)).val+((back j t).select ((lead j p t).move (o,o))).val=
        weight j p o t+1 ∧
      1≤((back j t).select ((lead j p t).move (o,o))).val ∧
      (back j t).move ((lead j p t).move (o,o))=
        (if j=1 then !o else o,if j=1 then !o else o) := by decide +kernel
  obtain ⟨f,g,k⟩ := e i s.pos s.odd b
  unfold Meter.Key.ok Meter.Key.update pair
  refine ⟨by omega,by omega,?_,k⟩
  dsimp only [move]
  omega

theorem physical {x u : RingScan.Tape} {n : Nat} {i : PC} {s : Token} {b : Bool}
    (hn : 2≤n) (h : 0<s.count) (a : Meter.State x n s.count (pair s))
    (d : drop x n=word i s.pos b u)
    (o : Meter.Open (steps x 2424) (n+3708)) :
    Meter.State (steps x 2424) (n+3708) (move i s b).count (pair (move i s b)) ∧
    drop (steps x 2424) (n+3708)=u ∧
    steps x 2439 (n+3718)=decide ((move i s b).count=0) := by
  obtain ⟨r,f,k,g⟩ := keys i s b h
  obtain ⟨_,l,q⟩ := (lead i s.pos b).tick hn a (s:=(back i b).load u) d r
  obtain ⟨_,m,v⟩ := (back i b).tick (by omega) l q f
  rw [k,g,←steps_add,Nat.add_assoc] at m
  rw [←steps_add,Nat.add_assoc] at v
  refine ⟨m,v,?_⟩
  have z := m.zero (by omega) o
  rw [Meter.probe,←steps_add,Nat.add_assoc] at z
  exact z

/-- Pair orientation on every depletion is 00, so conditional recharge
does not need to erase the auxiliary register. -/
def Live (i : PC) (s : Token) := 0<s.count ∧ (s.odd=true → i=1)

theorem exhausted {i : PC} {s : Token} {b : Bool} (h : Live i s)
    (e : (move i s b).count=0) : (move i s b).odd=false := by
  have v : i=1 → s.odd=false → 1≤weight i s.pos s.odd b := by
    intro k l
    rw [k,l]
    cases b <;> simp [weight]
  obtain ⟨f,g⟩ := h
  simp only [move] at e ⊢
  by_cases q : i=1
  · simp [q]
    cases a : s.odd with
    | false => have := v q a;omega
    | true => rfl
  · simp [q];cases a : s.odd with
    | false => rfl
    | true => exact (q (g a)).elim

theorem full.live (i : PC) (p : Digit) : Live i (full i p) := by
  have e : ∀j : PC,0<capacity j := by decide
  exact ⟨e i,by simp [full]⟩

theorem next.live {x : Cell} (h : Live x.stage x.gauge) :
    Live (next x).stage (next x).gauge := by
  obtain ⟨i,s,_|⟨b,w⟩⟩ := x
  · exact h
  rw [next,finish]
  split
  · exact full.live _ _
  · rename_i e
    refine ⟨Nat.pos_of_ne_zero e,?_⟩
    by_cases q : i=1
    · exact fun _ => q
    · simpa only [move,if_neg q] using h.2

theorem live (x : Machine) (n : Nat) :
    Live (run (enter x) n).stage (run (enter x) n).gauge := by
  induction n with
  | zero => exact full.live _ _
  | succ n ih => rw [run.add];exact next.live ih

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort.Balance
