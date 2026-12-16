import Rule30.CopperPrismTrain

/-! One chosen block number works for every marked cyclic tag program and input. Empty continuations use the same arithmetic as live ones, with a high default and no report. -/
namespace Rule30.Copper.Prism
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
def command (j : Nat) := 8*j+4
def tape (j : Nat) := (current p w (command j)).tape
def head (j : Nat) := (tape p w j).headD true
def elapsed (j : Nat) := Queue.Binary.elapsed (program p) (input w) (command j)
def socket (j : Nat) : Socket := ⟨program p,command j,elapsed p w j,0⟩

theorem active (j : Nat) {a : Cell} {u : Tape} (h : stream p w j=a::u) :
    tape p w j=bridge a++spell (u++early p j a) := by
  rw [tape,command,transition,show current p w (8*j)=block p j (a::u)
    from packetAt p w h,contact];rfl

theorem quiet (j : Nat) (h : stream p w j=[]) : tape p w j=[] := by
  have g : halted (current p w (8*j)) := by
    have e := (tracks p w j).2
    rw [h] at e
    exact e
  rw [tape,command,transition,Siren.freeze g];exact g

theorem low (j : Nat) : head p w j=false ↔ Mark p w j := by
  unfold head Mark
  cases e : stream p w j with
  | nil => rw [quiet p w _ e];simp
  | cons a v =>
    rw [active p w _ e]
    cases a <;> simp [bridge,Flag.mark]

theorem front (j : Nat) : Flag.front (tape p w j) ↔ Mark p w j := by
  constructor
  · rintro ⟨v,h⟩
    apply (low p w j).mp
    rw [head,h];rfl
  rintro ⟨v,h⟩
  exact ⟨_,active p w _ h⟩

theorem prefixLive (i : Nat) (h : (current p w i).tape≠[]) :
    live (program p) (input w) (i+1) := by
  intro j l e
  have z : halted (current p w j) := e
  apply h
  rw [show i=j+(i-j) by omega,transition,Siren.freeze z]
  exact z

theorem ageBound (i : Nat) : age 0 (input w)≤age i (current p w i).tape := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    by_cases h : (current p w i).tape=[]
    · rw [h] at ih
      refine Nat.le_trans ih (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2)
        (Nat.le_succ _)) ?_)
      change 5≤2*body _+5;omega
    let c := {(socket p w 0).clock with E:=age 0 (input w)}
    have e := (Queue.Binary.reaches (c:=c) rfl (prefixLive p w i h)).2.1
    exact Nat.le.intro e

theorem timing (j : Nat) :
    age 0 (input w)+elapsed p w j=age (command j) (tape p w j) :=
  Nat.add_sub_of_le (ageBound p w _)

theorem scheduled (j : Nat) (h : Mark p w j) : (socket p w j).Meets (input w) false := by
  obtain ⟨v,e⟩ := (front p w j).mpr h
  have a := timing p w j
  rw [e] at a
  refine ⟨prefixLive p w _ ?_,⟨true::true::false::v,e,a⟩⟩
  change tape p w j≠[]
  rw [e];exact List.cons_ne_nil _ _

end Rule30.Copper.Prism
