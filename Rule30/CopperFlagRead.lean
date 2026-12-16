import Rule30.CopperFlagSync

/-! Every source command has a unique duration from the physical row.
A first generated 0110 and its later arrival at the head are separate tests. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Loop (Setup)
open Queue.Binary (parse Move)
set_option maxRecDepth 4096
def Reads (c : Clock) (x : Row) :=
  ∃i y,parse c 18 x i (mark++y)=true

def Contains (c : Clock) (x : Row) :=
  ∃i u v,parse c 18 x i (u++mark++v)=true

theorem decoded {c : Clock} {s : CTS.Config program} {t : Nat}
    (h : Queue.Binary.State c s t) :
    (guarded s ↔ Reads c (c.row t)) ∧ (detected s ↔ Contains c (c.row t)) := by
  obtain ⟨k,_,e,l⟩ := h
  rw [show (Queue.Fast.raw program).length=18 by decide] at l
  have g := Queue.Binary.parsed c e l
  constructor
  · constructor
    · rintro ⟨v,p⟩
      exact ⟨k,v,(g ..).mpr ⟨rfl,p.symm⟩⟩
    rintro ⟨i,v,p⟩
    exact ⟨v,((g ..).mp p).2.symm⟩
  constructor
  · rintro ⟨u,v,p⟩
    exact ⟨k,u,v,(g ..).mpr ⟨rfl,p.symm⟩⟩
  rintro ⟨i,u,v,p⟩
  exact ⟨u,v,((g ..).mp p).2.symm⟩

def shape : List Nat := [7,6,1,0,0,1,3]

variable (n : Nat) (b : Bool)

theorem literalTable : Queue.Binary.Loaded (sender n b) program := loaded _ _ _ _

theorem advance (i : Nat) (l : live program (input n b) (i+1)) :
    let c := sender n b
    let t := strobe n b i
    let s := current n b i
    Queue.Binary.State c s t ∧ parse c 18 (c.row t) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Move c shape (c.row t) d ↔ d=k) ∧
      t+k=strobe n b (i+1) ∧ Queue.Binary.State c (CTS.next s) (t+k) := by
  have z := Queue.Binary.move (literalTable n b) rfl l
  rw [show (Queue.Fast.raw program).length=18 by decide,
    show Queue.Fast.shape program=shape by decide] at z
  exact z

theorem firstRead :
    let c := sender n b
    let t := epoch n
    let s := current n b (count n)
    s.tape=produced n b ∧
    Queue.Binary.State c s t ∧ parse c 18 (c.row t) (count n) (produced n b)=true ∧
    (Reads c (c.row t) ↔ b=false) ∧
    ∀i<count n, ¬Reads c (c.row (strobe n b i)) := by
  have h := advance n b _ (lives n b (count n) (Or.inr (Nat.le_refl _)))
  dsimp only at h ⊢
  rw [common] at h
  have y : (current n b (count n)).tape=produced n b := by rw [generated];rfl
  refine ⟨y,h.1,by rw [←y];exact h.2.1,(decoded h.1).1.symm.trans ?_,?_⟩
  · cases b
    · exact iff_of_true (firstHead _) rfl
    exact iff_of_false (fun g => (liveLong _ _).2 (atFront g)) (by decide)
  intro i l r
  have v := advance n b i (lives _ _ _ (Or.inr (by omega)))
  exact (clear _ _ _ l).2 ((decoded v.1).1.mpr r)

theorem firstWritten :
    let c := sender n false
    let j := stage n+3
    Contains c (c.row (strobe n false j)) ∧
    ∀i<j, ¬Contains c (c.row (strobe n false i)) := by
  have z : stage n+3≤count n := by unfold count pass;omega
  have h := advance n false _ (lives n false _ (Or.inr z))
  refine ⟨(decoded h.1).2.mp (firstGeneration n).1,?_⟩
  intro i l r
  have u := advance n false i (lives _ _ _ (Or.inr (by omega)))
  exact (firstGeneration n).2 i l ((decoded u.1).2.mpr r)

theorem silentAll (i : Nat) :
    let c := sender n true
    ¬Contains c (c.row (strobe n true i)) := by
  have h := advance n true i (lives n true _ (Or.inl rfl))
  exact fun g => (liveLong n i).2 ((decoded h.1).2.mpr g)

end Rule30.Copper.Flag
