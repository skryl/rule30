import Rule30.HiddenFollowPhaseScriptControl

/-!
A fixed pair of raw cells identifies the opcode at any program
index. Known clock inversions depend only on this index. The
initial register and all preceding opcodes are irrelevant.
-/
namespace Rule30.HiddenFollow.Phase.Script
open HiddenTile

set_option maxRecDepth 22000
set_option maxHeartbeats 30000000

theorem pin_check : ∀ b, ∀ p : Fin 34,
    (body b p.val).testBit (span b-360)=(b ^^ bias p.val) := by decide +kernel

theorem pin (b : Bool) (p : Nat) :
    (body b p).testBit (span b-360)=(b ^^ bias p) := by
  have z := pin_check b ⟨p%34,by omega⟩
  dsimp only [body,bias] at z ⊢
  rwa [Nat.mod_mod] at z

variable {x : Row} {j : Int} {p : Nat} {u v : List Symbol}

theorem Deck.skip (h : Deck x j p (u++v)) :
    Deck x (j-↑(width u)) (p+shift u) v := by
  induction u generalizing j p with
  | nil => simpa [width,shift] using h
  | cons a u ih =>
    rw [List.cons_append,Deck] at h
    rw [width,shift,show j-↑(a.width+width u)=j-↑a.width-↑(width u) by omega,
      ←Nat.add_assoc]
    exact ih h.2

theorem Deck.pin {b : Bool} (h : Deck x j p (.bit b::v)) :
    x (j-360)=(b ^^ bias p) := by
  have l : 360≤span b := by cases b <;> decide
  rw [Deck] at h
  have e := h.1 (span b-360) (by change _<span b;omega)
  change x (j-↑(span b)+↑(span b-360:Nat))=(body b p).testBit (span b-360) at e
  rwa [Script.pin,show j-↑(span b)+↑(span b-360:Nat)=j-360 by omega] at e

def prior := List.replicate 56 zero++List.replicate 255 .rest++times 5 [one,zero]++[one]

theorem prior_size : width prior=120951 ∧ shift prior=6991 := by decide +kernel

def opcode (x : Row) (j : Int) (p : Nat) : Op :=
  if x (j-360) ^^ bias p then .hold
  else .write (x (j-121311) ^^ bias (p+6991))

theorem Deck.opcode {a : Op} (h : Deck x j p (slot a++v)) :
    Script.opcode x j p=a := by
  cases a with
  | hold =>
    have r : Deck x j p (.bit true::(List.replicate 102 one++v)) := h
    simp [Script.opcode,r.pin]
  | write b =>
    have r : Deck x j p (.bit false::(List.replicate 55 zero++List.replicate 255 .rest++
      times 5 [one,zero]++[one,.bit b,.bit (!b)]++v)) := h
    have z : Deck x j p (prior++(.bit b::.bit (!b)::v)) := by
      simpa only [prior,slot,List.append_assoc,List.cons_append,List.nil_append] using h
    have y := z.skip.pin
    rw [prior_size.1,prior_size.2,show j-↑(120951:Nat)-360=j-121311 by omega] at y
    simp [Script.opcode,r.pin,y]

theorem tape_append (u v : List Op) : tape (u++v)=tape u++tape v := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,tape,tape,ih,List.append_assoc,List.cons_append]

theorem pins (a b c : Bool) (u v : List Op) (op : Op) :
    let x := load a b c (u++op::v)
    opcode x (-2931-124176*↑u.length) (16+26*u.length)=op := by
  have r := (loaded a b c (u++op::v)).2
  rw [Deck] at r
  have h : Deck (load a b c (u++op::v)) (-2931) 16 (tape (u++op::v)) := r.2
  rw [tape_append] at h
  have z := h.skip
  obtain ⟨w,l⟩ := shape u
  rw [w,show (↑(124176*u.length:Nat):Int)=124176*↑u.length by omega,tape] at z
  exact (z.rephase (q:=16+26*u.length) (by omega)).opcode

end Rule30.HiddenFollow.Phase.Script
