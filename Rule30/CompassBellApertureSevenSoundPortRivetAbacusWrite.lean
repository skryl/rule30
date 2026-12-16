import Rule30.CompassBellApertureSevenSoundPortRivetAbacus

/-! The three possible phases of the generated one write 001,
00 or 1. After three commands all remaining zeros have the
same length, with one data symbol at the tail. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Compass.Pulse (Word)
open Tally (Data unequal slot)

def noneHigh (p : Data) := !p.1 && !p.2
def bothHigh (p : Data) := p.1 && p.2
def writeOne (p : Data) (m : Nat) :=
  slot (bothHigh p) false ++ slot (!noneHigh p) true ++ zeros m ++
    slot (noneHigh p) false ++ slot (noneHigh p) false ++ slot (noneHigh p) true
def writeTwo (p : Data) (m : Nat) :=
  slot (bothHigh p) true ++ zeros m ++ slot (!bothHigh p) false ++
    slot (!bothHigh p) (noneHigh p)
def hold (n : Nat) (b : Bool) := zeros n ++ [b]
def payload (p : Data) := !unequal p

variable {w : Word} {p : Data} {m j : Nat}

theorem shiftZero (m : Nat) : zeros m ++ [false]=false::zeros m := by
  rw [zeros,←List.replicate_succ',List.replicate_succ]

theorem pushZero (m : Nat) (z : Word) :
    zeros m ++ false::z=false::(zeros m ++ z) := by
  change zeros m ++ ([false]++z)=_
  rw [←List.append_assoc,shiftZero]
  rfl

theorem firstWrite (p : Data) (m : Nat) :
    CTS.next (cfg 3 (fan p ++ zeros m))=cfg 4 (writeOne p m) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [CTS.next,cfg,program,fan,slot,writeOne,bothHigh,noneHigh,List.append_assoc] <;> rfl

theorem secondWrite (p : Data) (l : 1≤m) :
    CTS.next (cfg 4 (writeOne p m))=cfg 5 (writeTwo p m) := by
  obtain ⟨u,rfl⟩ : ∃u : Nat,m=u+1 := ⟨m-1,by omega⟩
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [CTS.next,cfg,program,writeOne,writeTwo,slot,bothHigh,noneHigh,
      show zeros (u+1)=false::zeros u by rfl,List.append_assoc] <;> first | rfl |
    exact ⟨rfl,pushZero _ _⟩

theorem thirdWrite (p : Data) (l : 1≤m) :
    CTS.next (cfg 5 (writeTwo p m))=cfg 6 (hold m (payload p)) := by
  obtain ⟨u,rfl⟩ : ∃u : Nat,m=u+1 := ⟨m-1,by omega⟩
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [CTS.next,cfg,program,writeTwo,slot,bothHigh,noneHigh,hold,payload,unequal,
      show zeros (u+1)=false::zeros u by rfl,List.append_assoc] <;> first | rfl |
    exact ⟨rfl,pushZero _ _⟩

theorem writes (p : Data) (w : Word) (l : 1≤w.length) :
    current p w (start w.length+1)=cfg 4 (writeOne p w.length) ∧
    current p w (start w.length+2)=cfg 5 (writeTwo p w.length) ∧
    current p w (release w.length)=cfg 6 (hold w.length (payload p)) := by
  rw [release,add _ _ _ 1,add _ _ _ 2,add _ _ _ 3,rear]
  change CTS.next _=_ ∧ CTS.next (CTS.next _)=_ ∧ CTS.next (CTS.next (CTS.next _))=_
  rw [firstWrite,secondWrite _ l,thirdWrite _ l]
  exact ⟨rfl,rfl,rfl⟩

theorem move (k n : Nat) (b : Bool) :
    CTS.next (cfg k (hold (n+1) b))=cfg (k+1) (hold n b) := by
  change CTS.Config.mk ⟨(k%7+1)%7,_⟩ (hold n b)=_
  simp [cfg,Nat.mod_add_mod]

theorem body (p : Data) (w : Word) (l : 1≤w.length) (v : j≤w.length) :
    current p w (release w.length+j)=cfg (6+j) (hold (w.length-j) (payload p)) := by
  induction j with
  | zero => simpa using (writes p w l).2.2
  | succ j ih =>
    rw [←Nat.add_assoc,add _ _ _ 1,ih (by omega),
      show w.length-j=w.length-(j+1)+1 by omega]
    exact move _ _ _

theorem singleton (p : Data) (w : Word) (h : Good w.length) :
    current p w (release w.length+w.length)=cfg 6 [payload p] := by
  rw [body _ _ (by have := h.1;omega) (by omega),Nat.sub_self]
  simp [hold,zeros,cfg,Nat.add_mod _ w.length,h.2]

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
