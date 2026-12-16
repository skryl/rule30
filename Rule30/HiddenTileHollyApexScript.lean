import Rule30.HiddenTileHollyApexAlarm

/-! A repeating command script and an independently chosen mask of
transmission opportunities. All fourteen inputs have the same two
periodic exteriors. -/
namespace Rule30.TagRelay.Apex.Repeater
open HiddenTile.Ivy.Fifo (line)
open HiddenTile.Holly.Home.Sixteen (Nibble)

structure Script where
  size : Nat
  positive : 0<size
  code : Fin size → Op
  gate : Fin (13*size) → Bool

def play (s : Script) (n : Nat) := s.code ⟨n%s.size,Nat.mod_lt _ s.positive⟩
def permit (s : Script) (k : Nat) := s.gate ⟨k%(13*s.size),Nat.mod_lt _ (by have := s.positive;omega)⟩
def source (s : Script) : CTS.Program :=
  ⟨13*s.size,by have := s.positive;omega,fun j => instruction (play s) j.val⟩

theorem commandCycle (s : Script) (k : Nat) : play s ((k+13*s.size)/13)=play s (k/13) := by
  rw [show (k+13*s.size)/13=k/13+s.size by omega,play,play]
  congr 1
  exact Fin.ext (Nat.add_mod_right _ _)

theorem gateCycle (s : Script) (k : Nat) : permit s (k+13*s.size)=permit s k := by
  rw [permit,permit]
  congr 1
  exact Fin.ext (Nat.add_mod_right _ _)

theorem ruleCycle (s : Script) (k : Nat) :
    instruction (play s) (k+13*s.size)=instruction (play s) k := by
  rw [instruction,instruction,commandCycle,show (k+13*s.size)%13=k%13 by omega]

theorem agrees (s : Script) (k : Nat) :
    HiddenTile.Ivy.Fifo.table (source s) k=instruction (play s) k := by
  change instruction (play s) (k%(13*s.size))=instruction (play s) k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases a : k<13*s.size
    · rw [Nat.mod_eq_of_lt a]
    have p := s.positive
    have e : instruction (play s) ((k-13*s.size)%(13*s.size))=
        instruction (play s) (k-13*s.size) := ih _ (by omega)
    rw [show k=k-13*s.size+13*s.size by omega,Nat.add_mod_right,e,ruleCycle]

theorem repeats (s : Script) : Echo.Repeats (program (play s) (permit s)) (13*s.size) := by
  intro k
  rw [program,program,Nat.add_comm _ k]
  apply congrArg Bridge.compile
  funext i
  rw [apply,apply,show k+13*s.size+1=k+1+13*s.size by omega,gateCycle,
    table,table,commandCycle,show (k+13*s.size)%13=k%13 by omega]

def choose (s : Script) (w : List Bool) :=
  phase (here (play s) (permit s) (((List.finRange 14).find? fun i => tape i == w).getD 0) 0)

theorem identifies (s : Script) (r : Active) :
    choose s (tape r)=phase (here (play s) (permit s) r 0) := by
  have h : ∀a : Active,((List.finRange 14).find? fun i => tape i == tape a).getD 0=a :=
    by decide +kernel
  rw [choose,h]

theorem installed (s : Script) : ∃e : Encoding,∀r : Active,
    Start (e.row (tape r)) (play s) (permit s) r := by
  obtain ⟨e,g⟩ := (repeats s).encoding (by have := s.positive;omega) (choose s)
  refine ⟨e,fun r => ?_⟩
  have a := g (tape r)
  rw [identifies] at a
  exact a

theorem recurring (s : Script) (h : ∃k,permit s k=true) (b : Nat) :
    ∃j,b≤j ∧ permit s j=true := by
  obtain ⟨k,g⟩ := h
  induction b with
  | zero => exact ⟨k,Nat.zero_le _,g⟩
  | succ b ih =>
    obtain ⟨j,l,w⟩ := ih
    exact ⟨j+13*s.size,by have := s.positive;omega,(gateCycle s j).trans w⟩

variable {x : Row} {s : Script} {r : Active}

theorem afterLoss (g : Start x (play s) (permit s) r) (h : ∃k,permit s k=true)
    (b : Nat) :
    (∃t,b≤t ∧ detected x t) ↔ ∃k,line (source s) (tape r) k=[] := by
  constructor
  · rintro ⟨t,_,p⟩
    obtain ⟨k,_,u,_⟩ := (rolling g t).mp p
    exact ⟨k,(simulates (source s) (agrees s) r k).symm.trans u⟩
  rintro ⟨k,u⟩
  obtain ⟨j,l,w⟩ := recurring s h (k+b)
  rw [←simulates (source s) (agrees s)] at u
  exact ⟨length*j+2109,by unfold length;omega,
    (rolling g _).mpr ⟨j,rfl,remains u _ (by omega),w⟩⟩

theorem onExteriors (s : Script) (h : ∃k,permit s k=true) :
    ∃e : Encoding,∀r : Active,∀b : Nat,
    (∃t,b≤t ∧ detected (e.row (tape r)) t) ↔ ∃k,line (source s) (tape r) k=[] := by
  obtain ⟨e,g⟩ := installed s
  exact ⟨e,fun r => afterLoss (g r) h⟩

end Rule30.TagRelay.Apex.Repeater
