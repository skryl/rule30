import Rule30.ForwardLoomSpindleCircuit

/-! One quiet evaluation of the eleven-bit Bobbin pair tape.
The third bit is independent and survives. The first five returns
preserve four distinct residual queues. The following updates
merge only the alternatives that have exhausted their tape. -/
namespace Rule30.ForwardLoom.Spindle.Circuit
open HiddenTile.Ivy.Fifo (line Word)
open Bobbin (source stride)
open Bobbin.Logic (bit pair)
open Nand (Rest tape)

def pass (last : Bool) : Program
  | 0 | 1 => .pair
  | 2 | 3 | 4 => .cycle
  | 5 => .merge
  | 6 => if last then .publish else .relay
  | _ => .load

def queue (j : Nat) (s : Slots) : Word :=
  match j with
  | 0 => pair s.a s.b
  | 1 => bit s.a ++ [false] ++ bit s.b
  | 2 => [false] ++ bit s.a ++ bit s.b
  | 3 => tape (if s.a then (if s.b then .bx else .shortB)
               else (if s.b then .shortY else .fixed))
  | 4 => tape (if s.a then (if s.b then .shortB else .shortY)
               else (if s.b then .zeros else .fixed))
  | _ => tape (if s.a then (if s.b then .empty else .zeros)
               else (if s.b then .shortB else .fixed))

def next (s : Slots) : Slots := ⟨nand s.a s.b,s.c,nand s.a s.b⟩
def out (s : Slots) : Slots := ⟨!s.c,false,nand s.a s.b⟩

def result (s : Slots) : Word := if s.c then [] else tape .fixed

set_option maxHeartbeats 14000000
set_option maxRecDepth 6000
set_option Elab.async false

theorem lookup (b : Bool) (s : Slots) (j : Fin 7) :
    let v := eval (pass b) s j.val
    v.c=s.c ∧ queue j.val v=line source (pair s.a s.b) (5*j.val) := by
  rcases s with ⟨x,y,z⟩
  cases b <;> cases x <;> cases y <;> cases z <;> decide +revert +kernel

theorem done (s : Slots) : eval (pass false) s 7=next s ∧ eval (pass true) s 7=out s ∧
    eval (pass true) s 8=Nand.pending (nand s.a s.b) s.c := by
  rcases s with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem outcome (s : Slots) : line source (pair s.a s.b) 35=result (next s) ∧
    line source (pair s.a s.b) 35=result (out s) := by
  rcases s with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> exact ⟨rfl,rfl⟩

theorem vacant (s : Slots) :
    nand s.a s.b=true ↔ line source (pair s.a s.b) 35=[] := by
  rw [(outcome _).1,result,next]
  cases nand s.a s.b <;> simp [tape,pair,Bobbin.Logic.bit,Bobbin.Y]

theorem held (b : Bool) (s : Slots) :
    eval (pass b) s 1=⟨s.b,!s.a,s.c⟩ ∧ eval (pass b) s 2=⟨!s.a,!s.b,s.c⟩ :=
  ⟨rfl,rfl⟩

theorem terminal (b : Bool) (s : Slots) (j : Fin 7) :
    line source (pair s.a s.b) (5*j.val)=[] ↔
      5≤j.val ∧ (eval (pass b) s j.val).a=true ∧ (eval (pass b) s j.val).b=true := by
  rw [←(lookup b s j).2]
  generalize eval (pass b) s j.val=v
  rcases v with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> decide +revert +kernel

end Rule30.ForwardLoom.Spindle.Circuit
