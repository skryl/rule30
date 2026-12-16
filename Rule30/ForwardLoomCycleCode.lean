import Rule30.ForwardLoomCycleScript

/-! Both ends of the input are fixed periodic backgrounds. Frame
parity and a single raw bit choose each script segment. No release
time, issue position or accumulated phase enters the encoder. -/
namespace Rule30.ForwardLoom.Cycle
open Seam Watched Watched.Control

def initial := 616
def input (w : Word) := scan false w Cycle.initial
def cost (w : Word) := 54*(w.length+1)
def code := Probe.install (rail false) Cycle.cost (fun _ => Cycle.initial)

theorem startValue : low (home false) Cycle.initial := by rw [low];decide +kernel

theorem installed (w : Word) : Cycle.code.row w=input w := by
  apply Probe.encoded
  have a : Probe.Fixed Probe.settle 0 := fun _ _ => rfl
  have g := Recall.fixed a (raw false w)
  rw [Nat.zero_add,length] at g
  exact g

theorem answer (w : Word) : Answer (input w) 11 (first false w) :=
  response (o:=false) (q:=false) startValue w

def date (i : Nat) := 54*i+22

theorem markedAt {w : Word} {i : Nat} (h : first false w=some i) :
    Seam.First (start w) (whereAt w i) ∧
    Sent (input w) (Cycle.date i) ∧ Missing (input w) (27*i+11) ∧
    firstGap (input w) (Cycle.date i) := by
  have g := answer w
  rw [h,Answer] at g
  rw [Cycle.date,show 54*i+22=2*(27*i+11) by omega]
  exact ⟨(firstMark h).2,g.packet,g.missed,g.first⟩

theorem never {w : Word} (h : first false w=none) :
    Seam.Safe (start w) ∧ ¬alarm.eventually (input w) ∧
    (∀j,beat (input w) j=true) ∧ ¬doubleLow (input w) := by
  have g := answer w
  rw [h,Answer] at g
  exact ⟨noMark h,g.silent,g.high,g.intact⟩

theorem exact (w : Word) :
    (doubleLow (input w) ↔ Halts CTS.next marked (start w)) ∧
    (alarm.eventually (input w) ↔ Halts CTS.next marked (start w)) ∧
    (broken (input w) ↔ Halts CTS.next marked (start w)) := by
  rw [source]
  cases h : first false w with
  | none =>
    obtain ⟨_,a,b,c⟩ := never h
    have d : ¬broken (input w) := by
      rintro ⟨j,g⟩
      exact Bool.false_ne_true (g.symm.trans (b j))
    simp [a,c,d]
  | some i =>
    obtain ⟨_,a,b,c⟩ := markedAt h
    have v : doubleLow (input w) := ⟨_,c.1⟩
    have l : alarm.eventually (input w) := ⟨_,a.1.1⟩
    have f : broken (input w) := ⟨_,b.1⟩
    simp [v,l,f]

end Rule30.ForwardLoom.Cycle
