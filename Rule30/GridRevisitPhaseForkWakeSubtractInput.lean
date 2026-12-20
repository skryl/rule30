import Rule30.GridRevisitPhaseForkWakeSubtractCheck

/-!
A fixed 44-cell western receiver supplies the six literals to the
arithmetic gate. The register and command arrive through different
parts of the same pulse. The two bits of storage are still present
after the register of the preceding program was cleared and reloaded.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract
open HiddenFollow.Phase HiddenTile
open Ruler (frame)
open Relay (put)
open Table (clock)
open Table.Logic (index number)
open LampStop.Octave.Half.Band (Idle)
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 800

def back (t : Nat) := (1088-t%1088)%1088
def board (x : Row) (j : Int) (p t : Nat) : Row := fun i =>
  if i<j-3577 then false
  else if i<j-3533 then (state (back (t+2438))).testBit (i-(j-3577)).toNat
  else Table.connect x j p t 0 i
def machine (k : Nat) (a b c : Bool) := board (Table.Logic.chain k a b c) (-54395) 475 52447
def date (k : Nat) (a b : Bool) := 55158+36720*k+68*index a b
def ray : Int := -57972

variable {x : Row} {j : Int} {p t k : Nat} {a b c : Bool}

theorem west (i : Int) (l : i<j-3577) : board x j p t i=false := by
  rw [board,if_pos l]

theorem same (i : Int) (l : j-3533≤i) :
    board x j p t i=Table.connect x j p t 0 i := by
  rw [board,if_neg (by omega),if_neg (by omega)]

theorem east (i : Int) (l : j≤i) : board x j p t i=x i := by
  rw [same _ (by omega),Table.east i l]

theorem placed (x : Row) (j : Int) (p t : Nat) :
    Plate (board x j p t) j p false ∧
    Strip (board x j p t) (j-3261-272) 272 (Table.layer (Table.back (t+2438))) ∧
    Strip (board x j p t) (j-3261-272-44) 44 (state (back (t+2438))) := by
  have v := Table.placed x j p t 0
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [same _ (by rw [show width false=3261 by rfl];omega)]
    exact v.1 i l
  · intro i l
    rw [same _ (by omega)]
    exact v.2.1 i l
  intro i l
  rw [board,if_neg (by omega),if_pos (by omega),
    show (j-3261-272-44+↑i-(j-3577)).toNat=i by omega]

private theorem wait (u v : Nat) (e : u%68=v%68)
    (s : Strip x (j-44) 44 (state u))
    (h : Idle (fun i => clock (v+i)) x j t) :
    Strip (frame x t) (j-44) 44 (state (u+t)) := by
  have step (i : Nat) :
      state (u+i)<2^44 ∧ eff (state (u+i))=edge (u+i) ∧
      ∀q : Fin 4,eff q.val=clock (v+i) →
      tick (2^44*q.val+state (u+i))%2^44=state (u+(i+1)) := by
    have z := stable (u+i)
    rw [Nat.add_assoc,Table.clock,show (u+i)%68=(v+i)%68 by omega] at z
    exact z
  exact (LampStop.Octave.Half.Band.idle (c:=fun i => edge (u+i)) (vAt:=fun i => state (u+i))
    (by decide) step s h).1

theorem arrive (u : Fetch.Signal x j p (t+34*number k a b) c) :
    let y := board x j p t
    let r := j-3261-272
    let v := t+2438+34*number k a b
    frame y v (j-3261+33)=c ∧
    Strip (frame y (v+229)) r (Table.size false c c) (Table.detail false c c) ∧
    Strip (frame y (v+229)) (r-44) 44 (inlet k a b) := by
  let v := t+2438+34*number k a b
  let y := board x j p t
  obtain ⟨q,w,d⟩ := placed x j p t
  obtain ⟨l,h,f⟩ := Table.prepare q w (Table.transport u east)
  have g := wait (back (t+2438)) (Table.back (t+2438))
    (by unfold back Table.back;omega) d f
  have e : Half.parity (number k a b)=false := by
    rw [Half.parity,decide_eq_false (by unfold number;omega)]
  rw [e] at l
  have o : frame y v (j-3261+33)=c :=
    (h 33 (entrance c).1).trans (entrance c).2.1
  have r : put (frame y v) (j-3261+33) c=frame y v := by
    funext i
    rw [put]
    split
    · subst i;exact o.symm
    rfl
  have a' := Table.fly l h c
  change LampStop.Octave.Half.Band.Flight (fun i => clock (0+i))
    (put (frame y v) (j-3261+33) c) (j-3261-272) 229 _ _ at a'
  rw [r] at a'
  have s := wait (back (t+2438)+v) 0 (by unfold back v number;omega) g a'.1
  have n := a'.2
  rw [←Ruler.add] at n s
  have p' : state (back (t+2438)+v+229)=inlet k a b := by
    rw [inlet,state,state,show (back (t+2438)+v+229)%1088=
      (229+68*index a b+36720*k)%1088 by unfold v number back;omega]
  rw [p'] at s
  exact ⟨o,n,s⟩

theorem active (s : Strip x j (Table.size false c c) (Table.detail false c c))
    (z : Strip x (j-44) 44 (inlet k a b)) :
    x (j-44+2)=units k ∧ Strip (frame x 44) (j-44) 6 (window k a b c) := by
  have w := Pace.join z s (stable _).1
  have g : Packet.Has (Fir.view x (j-44)) 0 (44+Table.size false c c)
      (2^44*Table.detail false c c+inlet k a b) := by
    intro i l
    rw [Fir.view,Int.zero_add]
    exact (w i l).symm
  obtain ⟨u,m⟩ := verified k a b c
  obtain ⟨e,_⟩ := (TagRelay.Sixteen.Ending.begin g).advance m
  rw [Tap.plane] at e
  refine ⟨(z 2 (by decide)).trans u,?_⟩
  intro i l
  have q := e i l
  rw [Int.zero_add] at q
  exact q.symm

private theorem layout (k : Nat) (a b c : Bool) :
    let w := window k a b c
    w.testBit 0=twos k a b ∧ w.testBit 2=units k ∧ w.testBit 3=trigger a b c ∧
    w.testBit 4=false ∧ w.testBit 5=true ∧ (trigger a b c=true → w.testBit 1=false) := by
  dsimp only [window,twos]
  cases a <;> cases b <;> cases c <;> cases units k <;> cases units (k/2) <;> decide

theorem gate (w : Strip x j 6 (window k a b c)) :
    Gate x j (twos k a b) (units k) (trigger a b c) := by
  obtain ⟨r,s,d,f,g,h⟩ := layout k a b c
  exact ⟨by simpa using (w 0 (by decide)).trans r,(w 2 (by decide)).trans s,
    (w 3 (by decide)).trans d,(w 4 (by decide)).trans f,(w 5 (by decide)).trans g,
    fun l => (w 1 (by decide)).trans (h l)⟩

theorem contact (k : Nat) (a b c : Bool) :
    let x := machine k a b c
    let t := date k a b
    frame x (t-273) (-57623)=c ∧ frame x (t-44) (ray+2)=units k ∧
    Gate (frame x t) ray (twos k a b) (units k) (trigger a b c) := by
  obtain ⟨l,d,s⟩ := arrive (Table.Logic.pulse k a b c)
  obtain ⟨q,w⟩ := active d s
  rw [←Ruler.add] at w
  rw [show 52447+2438+34*number k a b=date k a b-273 by unfold number date;omega] at l
  rw [show 52447+2438+34*number k a b+229=date k a b-44 by unfold number date;omega] at q
  rw [show 52447+2438+34*number k a b+229+44=date k a b by unfold number date;omega] at w
  exact ⟨l,q,gate w⟩

theorem compute (k : Nat) (a b c : Bool) :
    let x := machine k a b c
    let t := date k a b
    value (frame x (t+2) ray) (frame x (t+1) (ray+2)) =
      (value (frame x t ray) (frame x t (ray+2))+4-(trigger a b c).toNat)%4 := by
  have g := (contact k a b c).2.2
  dsimp only
  rw [Ruler.add,Ruler.add,g.1,g.2.1]
  exact g.update

theorem decrement (k : Nat) (c : Bool) :
    let x := machine k false false c
    let t := date k false false
    value (frame x t ray) (frame x t (ray+2))=k%4 ∧
    value (frame x (t+2) ray) (frame x (t+1) (ray+2))=(k%4+4-c.toNat)%4 := by
  have g := (contact k false false c).2.2
  have r : value (frame (machine k false false c) (date k false false) ray)
      (frame (machine k false false c) (date k false false) (ray+2))=k%4 := by
    rw [g.1,g.2.1,twos]
    simp only [Bool.false_and,Bool.xor_false,value,units]
    by_cases s : k%2=1 <;> by_cases l : k/2%2=1 <;>
      simp [s,l] <;> omega
  have u := compute k false false c
  dsimp only at u
  rw [r,show trigger false false c=c by simp [trigger]] at u
  exact ⟨r,u⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract
