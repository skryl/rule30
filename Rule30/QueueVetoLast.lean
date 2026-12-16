import Rule30.CompassQueueBinaryPath

/-! A four-slot compiler for arbitrary cyclic tag systems.
Each bit is 0 b 0 1. A leading inert one makes even a source
that starts empty pass through a real last command. -/
namespace Rule30.QueueVeto.Last
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open CTS (Program Config initial next halted)
set_option maxRecDepth 8192

def code : Word → Word
  | [] => []
  | b::w => false::b::false::true::code w

def input (w : Word) := true::code w

def expand (p : Program) : Program where
  size := 4*p.size
  positive := Nat.mul_pos (by decide) p.positive
  rules j := if j.val%4=2 then code (p.rules ⟨j.val/4,by have := j.isLt;omega⟩) else []

def phase (p : Program) (i : Fin p.size) (k : Nat) : Fin (expand p).size :=
  ⟨(4*i.val+k)%(4*p.size),Nat.mod_lt _ (expand p).positive⟩

def rot {p : Program} (i : Fin p.size) : Fin p.size :=
  ⟨(i.val+1)%p.size,Nat.mod_lt _ p.positive⟩

def lift {p : Program} (s : Config p) : Config (expand p) :=
  ⟨phase p s.phase 0,input s.tape⟩

def path (p : Program) (w : Word) := state (expand p) (input w)

theorem join (u v : Word) : code (u++v)=code u++code v := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,code,code,ih];rfl

theorem codeLength (w : Word) : (code w).length=4*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [code,List.length_cons,ih];omega

theorem faithful (u v : Word) (h : code u=code v) : u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [code]
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      simp only [code,List.cons.injEq] at h
      rw [h.2.1,ih _ h.2.2.2.2]

theorem empty (w : Word) : code w=[] ↔ w=[] := by
  cases w <;> simp [code]

variable (p : Program) (i : Fin p.size)

theorem pushed (k : Nat) :
    rot (p:=expand p) (phase p i k)=phase p i (k+1) := by
  apply Fin.ext
  change ((4*i.val+k)%(4*p.size)+1)%(4*p.size)=(4*i.val+(k+1))%(4*p.size)
  rw [Nat.mod_add_mod,Nat.add_assoc]

theorem wrap : phase p i 4=phase p (rot (p:=p) i) 0 := by
  apply Fin.ext
  change (4*i.val+4)%(4*p.size)=(4*((i.val+1)%p.size))%(4*p.size)
  rw [show 4*i.val+4=4*(i.val+1) by omega,Nat.mul_mod_mul_left,
    Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ p.positive) (by decide))]

theorem active : (expand p).rules (phase p i 2)=code (p.rules i) := by
  have v : (phase p i 2).val=4*i.val+2 := Nat.mod_eq_of_lt (by have := i.isLt;omega)
  simp only [expand,v,if_pos (show (4*i.val+2)%4=2 by omega)]
  congr 2
  apply Fin.ext
  dsimp;omega

theorem silent : (expand p).rules (phase p i 0)=[] := by
  have v : (phase p i 0).val%4=0 := by
    change ((4*i.val+0)%(4*p.size))%4=0
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]
    omega
  simp only [expand,v,if_neg (by decide : ¬ (0:Nat)=2)]

end Rule30.QueueVeto.Last
