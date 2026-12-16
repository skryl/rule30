import Rule30.ForwardLoomBobbinHead
import Rule30.BobbinLaceDate
import Rule30.TwoCM

/-! An explicit input-length deadline on the union of the delayed
Bobbin trials and the interleaved Lace comparisons. No recognition
of the promise or choice of input family is needed at run time. -/
namespace Rule30.ForwardLoom.Bobbin.AlarmBound
open HiddenTile.Ivy.Fifo (Word line)
open Fifo
set_option Elab.async false

def Covered (w : Word) :=
  (∃d,w=seed d .x ∨ w=seed d .y ∨ w=seed d .w) ∨
  (∃u,w=Lace.start u)

def budget (w : Word) := (26*w.length)/5-4
def empty (w : Word) := ∃t,line source w t=[]
def answer (w : Word) : Bool := (line source w (budget w)).isEmpty

theorem sharp (d t : Nat) :
    line source (seed d .w) t=[] ↔ budget (seed d .w)≤t := by
  rw [terminalTime]
  have h : (seed d .w).length=5*pads d+5 := by
    simp only [seed,tape,caps,Nat.sub_zero,List.length_append,copies.length]
    rw [show P.length=5 by rfl,show W.length=5 by rfl]
  rw [budget,h];omega

theorem lace (u : Lace.Pairs) : Lace.last u≤budget (Lace.start u) := by
  have h : (Lace.code u).count true≤(Lace.code u).length := List.count_le_length
  rw [Lace.last,Lace.tally,budget,Lace.size]
  have := Lace.shape u
  omega

theorem bounded {w : Word} (h : Covered w) :
    empty w ↔ line source w (budget w)=[] := by
  refine ⟨?_,fun p => ⟨_,p⟩⟩
  rintro ⟨t,g⟩
  rcases h with ⟨d,rfl|rfl|rfl⟩|⟨u,rfl⟩
  · exact (persistent (i:=.x) (Or.inl rfl) d t g).elim
  · exact (persistent (i:=.y) (Or.inr rfl) d t g).elim
  · exact (sharp d _).mpr (Nat.le_refl _)
  exact (Lace.haltedAt u _).mpr ⟨((Lace.haltedAt u t).mp g).1,lace u⟩

theorem exactAnswer {w : Word} (h : Covered w) : answer w=true ↔ empty w := by
  rw [bounded h,answer]
  cases line source w (budget w) <;> simp

abbrev Compiler := Two.CM.Table → Two.CM.State → Word

def decideVia (c : Compiler) (p : Two.CM.Table) (s : Two.CM.State) : Bool := answer (c p s)

theorem decides (c : Compiler) (range : ∀p s,Covered (c p s))
    (faithful : ∀p s,empty (c p s) ↔ Two.CM.Terminates p s) (p s) :
    decideVia c p s=true ↔ Two.CM.Terminates p s :=
  (exactAnswer (range p s)).trans (faithful p s)

end Rule30.ForwardLoom.Bobbin.AlarmBound
