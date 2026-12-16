import Rule30.ForwardLoomSpindleNandData
import Rule30.ForwardLoomRetryFirst

/-! A NAND over actual tag exhaustion, with both all-time detector
equivalences and a fixed sensor. The 11 input is a permanent loop.
The oscillator reference repeats after the two initial pair shifts. -/
namespace Rule30.ForwardLoom.Spindle.Nand
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (line)
open Bobbin (source stride)
open Bobbin.Logic (pair)

def due (a b : Bool) := 5+2*a.toNat+b.toNat
def stamp (a b : Bool) := stride*due a b+952
def hit (a b : Bool) (t : Nat) := ∃k,t=stride*k+952 ∧ line source (pair a b) (5*k)=[]

variable {x y : Row} {a b : Bool}

theorem selected (a b : Bool) (n : Nat) :
    active (control n) (state control 0 (code (pending a b)) n) ↔
      ∃k,n=7*k ∧ line source (pair a b) (5*k)=[] := by
  constructor
  · intro h
    have z : n%7=0 := Decidable.byContradiction fun e => (Nat.ne_of_lt (quiet e)) h.1
    have e : n=7*(n/7) := by omega
    refine ⟨_,e,?_⟩
    rwa [e,computed,tests,vacant] at h
  rintro ⟨k,rfl,h⟩
  rwa [computed,tests,vacant]

theorem Loaded.alarm (g : Loaded x a b) (t : Nat) :
    (found x t ↔ hit a b t) ∧ (detector.fires (run x t) ↔ hit a b t) := by
  rw [Aligned.decode g,Aligned.detect g,and_self]
  constructor
  · rintro ⟨n,rfl,h⟩
    obtain ⟨k,rfl,u⟩ := (selected _ _ _).mp h
    exact ⟨k,by unfold anchor stride period;omega,u⟩
  rintro ⟨k,rfl,h⟩
  exact ⟨7*k,by unfold anchor stride period;omega,(selected _ _ _).mpr ⟨k,rfl,h⟩⟩

theorem Loaded.physical (g : Loaded x a b) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=stride*k+952 ∧ Retry.packet (run x (stride*k)) := by
  simp only [g.signal,(g.alarm t).2,hit]

theorem outcome (a b : Bool) (k : Nat) :
    line source (pair a b) (5*k)=[] ↔ (!(a && b))=true ∧ due a b≤k := by
  rw [Bobbin.Logic.pair,Bobbin.Logic.blocks]
  cases a <;> cases b <;> simp [due]

theorem Loaded.nand (g : Loaded x a b) (k : Nat) :
    detector.fires (run x (stride*k+952)) ↔ (!(a && b))=true ∧ due a b≤k := by
  rw [(g.alarm _).2,←outcome]
  constructor
  · rintro ⟨j,u,l⟩
    rwa [show k=j by unfold stride at u;omega]
  exact fun h => ⟨k,rfl,h⟩

theorem Loaded.first (g : Loaded x a b) (h : (!(a && b))=true) :
    Retry.First x (stamp a b) := by
  have r := (g.nand (due a b)).mpr ⟨h,Nat.le_refl _⟩
  refine ⟨confirmed r,r,fun t l => ?_⟩
  rw [(g.alarm t).1,(g.alarm t).2,and_self]
  rintro ⟨k,z,u⟩
  have := ((outcome _ _ _).mp u).2
  unfold stamp stride at *
  omega

theorem Loaded.never (g : Loaded x true true) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  rw [(g.alarm t).1,(g.alarm t).2,and_self]
  rintro ⟨k,_,u⟩
  exact Bobbin.Logic.forever _ u

theorem Loaded.recurs (g : Loaded x true true) (t : Nat) :
    run x (stride*3+t) sensor=run x (stride*2+t) sensor := by
  rw [run_add,run_add x]
  have a := g.after 3
  have b := g.after 2
  have e : supply control (7*3)=supply control (7*2) := repeats.same
  rw [Aligned,e] at a
  exact Seven.commonTrace (f:=control) (n:=7*2) (i:=0) a b _

end Rule30.ForwardLoom.Spindle.Nand
