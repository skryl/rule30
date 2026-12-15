import Rule30.TransitBracketSwitch

/-!
Changing one unmarked odd-position bit changes the preparation
age by a constant times a power of the layout radix. All adjacent
symbols, higher data and payloads are arbitrary.
-/
namespace Rule30.Transit.Bracket.Pilot
open Rotor.Front.Pair.Compass
open _root_.Rule30.Plan (pilot)
open Pulse (Word)
open Stride (Repeat)

abbrev program := pilot.prog

def rate := (Queue.panel program).P

theorem active : 0<rate := Nat.lt_of_le_of_lt (Nat.zero_le _) (Queue.timely (Queue.data program))

theorem binary : Switch (Binary.setup program) 8 (16*rate) := by
  intro u v h
  have a : 0<u.length := by unfold eligible at h;omega
  change Queue.stamp program _=Queue.stamp program _+_
  simp only [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,Queue.append]
  rw [Queue.body.eq_2 true v,Queue.body.eq_2 false v,show true.toNat=1 from rfl,
    show false.toNat=0 from rfl,show 2^(3*u.length)=8^(u.length-1)*8 by
      rw [←Nat.pow_mul (a:=2) (m:=3) (n:=u.length-1),show (8:Nat)=2^3 from rfl,
        ←Nat.pow_add,show 3*(u.length-1)+3=3*u.length by omega]]
  have e : 4+2*1+8*Queue.body v=4+2*0+8*Queue.body v+2 := by omega
  rw [e,Nat.mul_add _ _ 2,Nat.add_right_comm _ _ 1]
  simp only [Nat.mul_add,rate,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  omega

theorem binaryTail : Tail (Binary.setup program) := by
  have blank : ∀ j>Queue.stop program, (Queue.panel program).e.seed j=false :=
    HeadSplit.above _ _
  have r : Repeat (Queue.panel program).e.seed 2 (Queue.stop program+1) := by
    intro j l
    rw [(Pulse.dark blank 2).2 _ (by omega),blank _ (by omega)]
  exact tail (f:=Binary.setup program) r (fun n => Stride.Binary.common program n _)

theorem same (a : Bool) (u v : Word) :
    (u++a::true::v).head?=(u++a::false::v).head? := by cases u <;> rfl

theorem hexFlip (a : Bool) (u v : Word) :
    Ring.body (u++a::true::v)=Ring.body (u++a::false::v)+26*16^u.length := by
  induction u with
  | nil =>
    simp only [List.nil_append,Ring.body,List.head?_cons,List.length_nil,Nat.pow_zero]
    cases v.head? with
    | none => cases a <;> simp [Ring.digit] <;> omega
    | some b => cases a <;> cases b <;> simp [Ring.digit] <;> omega
  | cons b u ih =>
    rw [List.cons_append,List.cons_append,Ring.body,Ring.body.eq_2 b (u++a::false::v),
      same,ih,List.length_cons,Nat.pow_succ]
    omega

theorem hex : Switch Hex.board 16 832 := by
  intro u v h
  obtain ⟨s,a,rfl⟩ := endBit u (by unfold eligible at h;omega)
  change 32*(Ring.body _+1)+1=32*(Ring.body _+1)+1+832*16^_
  rw [List.append_assoc,List.append_assoc,List.length_append]
  simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil,
    Nat.add_sub_cancel]
  rw [hexFlip]
  omega

theorem hexTail : Tail Hex.board := by
  have r : Repeat HeadPilot.seed 26 0 := HeadPilot.reset
  have g (w : Word) : Hex.board.age w=Stride.Hex.age w := by
    simp [Hex.board,Stride.Hex.age,Ring.launch,Ring.scale]
  apply tail (f:=Hex.board) r
  intro n
  rw [g,g]
  exact Stride.Hex.common n _

theorem charge {j : Nat} (e : eligible j) :
    Bell.odd j=true ∧ Bell.armed pilot j=false := by
  rw [eligible] at e
  constructor
  · rw [Bell.odd,decide_eq_true e.1]
  rw [Bell.armed,decide_eq_false (by exact fun g => e.2 (congrArg Fin.val g))]

theorem adjacent (j : Nat) (a : Bool) (h : Option Bool) (e : eligible (j+1)) :
    Bell.digit pilot j a (some true)=Bell.digit pilot j a (some false)+22 ∧
    Bell.digit pilot (j+1) true h=Bell.digit pilot (j+1) false h+22 := by
  have h₁ := charge e
  have h₂ : Bell.odd j=false := by
    rw [Bell.odd,decide_eq_false (by unfold eligible at e;omega)]
  simp only [Bell.digit,Bell.cost,h₁.1,h₁.2,h₂]
  cases h with
  | none => cases a <;> cases Bell.armed pilot j <;>
      cases Bell.armed pilot (j+1+1) <;> decide
  | some b => cases a <;> cases b <;> cases Bell.armed pilot j <;>
      cases Bell.armed pilot (j+1+1) <;> decide

theorem bellFlip (z j : Nat) (a : Bool) (u v : Word) (e : eligible (j+u.length+1)) :
    Bell.body pilot z j (u++a::true::v)=
      Bell.body pilot z j (u++a::false::v)+1430*64^u.length := by
  induction u generalizing j with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at e
    have g := adjacent j a v.head? e
    simp only [List.nil_append,Bell.body,List.head?_cons,List.length_nil,Nat.pow_zero,g.1,g.2]
    omega
  | cons b u ih =>
    rw [List.length_cons,show j+(u.length+1)+1=j+1+u.length+1 by omega] at e
    rw [List.cons_append,List.cons_append,Bell.body,Bell.body.eq_2 pilot z j b (u++a::false::v),
      same,ih _ e,List.length_cons,Nat.pow_succ]
    omega

theorem bell (z : Nat) : Switch (Chime.setup pilot z) 64 45760 := by
  intro u v h
  obtain ⟨s,a,rfl⟩ := endBit u (by unfold eligible at h;omega)
  change 32*(Bell.body pilot z 0 _+1)+1=32*(Bell.body pilot z 0 _+1)+1+45760*64^_
  rw [List.append_assoc,List.append_assoc,List.length_append]
  simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil,
    Nat.add_sub_cancel]
  rw [bellFlip _ _ _ _ _ (by simpa only [List.length_append,List.length_cons,List.length_nil,
    Nat.zero_add] using h)]
  omega

theorem bellTail (z : Nat) : Tail (Chime.setup pilot z) := by
  have r : Repeat HeadPilot.seed 26 0 := HeadPilot.reset
  have g (w : Word) : (Chime.setup pilot z).age w=Stride.Chime.age pilot z w := by
    simp [Chime.setup,Stride.Chime.age,Bell.launch,Bell.unit]
  apply tail (f:=Chime.setup pilot z) r
  intro n
  rw [g,g]
  have e := Stride.Chime.common pilot pilot (fun _ => rfl) n z z [false,false] []
  rw [List.append_nil] at e
  exact e

end Rule30.Transit.Bracket.Pilot