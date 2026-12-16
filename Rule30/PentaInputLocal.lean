import Rule30.PentaInputPulse

/-! A continuously driven receiver with local self-timing.
The actual marker and its earliest date agree with the clocked
receiver. Tern's earlier copies and the final wire remain external. -/
namespace Rule30.Penta.Slant.Difference.Input.Listen
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 4096

def board (p : Two.CM.Table) (σ : Two.CM.State) (permit : Bits) :=
  runLine link (keep (emitted p σ) permit)

theorem sameDate {r s : Film} {d : Nat} (a : firstEnd r d) (b : firstEnd s d)
    (u : Nat) : firstEnd r u ↔ firstEnd s u := by
  have unique {x : Film} {t : Nat} (l : firstEnd x d) (m : firstEnd x t) : t=d := by
    have h := l.2.2 _ m.2.1
    have g := m.2.2 _ l.2.1
    unfold firstEnd at l m
    omega
  constructor
  · intro h;rw [unique a h];exact b
  intro h;rw [unique b h];exact a

theorem agrees (l : Line) (a : Bits) (u : Nat) :
    firstEnd (runLine l a) u ↔ firstEnd (l.board a) u := by
  by_cases h : ∃k,a k=true
  · obtain ⟨k,w⟩ := least h
    exact sameDate (timing _ _ w) (l.timing _ w) u
  exact iff_of_false (fun z => h ((delivered _ _).mp ⟨_,z.2.1⟩))
    (fun z => h ((l.delivered _).mp ⟨_,z.2.1⟩))

variable (p : Two.CM.Table) (σ : Two.CM.State) (permit : Bits)

theorem copy (k : Nat) :
    received link (keep (emitted p σ) permit) (link.land k)=
      (sender p σ (link.send k) (link.source k) && permit k) :=
  fixed _ _ _

theorem accepted : alarm (board p σ permit) ↔
    ∃k,Tern.signal p σ k=true ∧ permit k=true := by
  rw [board,delivered,raw]
  simp only [keep,Bool.and_eq_true]

theorem sound (e : alarm (board p σ permit)) : Two.CM.Terminates p σ := by
  obtain ⟨k,b,_⟩ := (accepted p σ permit).mp e
  exact (Tern.universal _ _).mp ⟨k,b⟩

theorem retry (h : Reliable permit) :
    alarm (board p σ permit) ↔ Two.CM.Terminates p σ := by
  rw [accepted,←Input.accepted,Input.retry _ _ _ h]

theorem universal :
    alarm (board p σ (fun _ => true)) ↔ Two.CM.Terminates p σ :=
  retry _ _ _ ⟨0,fun _ _ => rfl⟩

theorem silent (e : ¬Two.CM.Terminates p σ) (t : Nat) :
    board p σ permit t=ground t := by
  have no := mt (sound p σ permit) e
  rw [board,runLine,exact] at no
  exact unmarked no t

theorem firstReport {k : Nat} (h : firstHigh (keep (Tern.signal p σ) permit) k) :
    firstEnd (board p σ permit) (link.admit k+1224) := by
  rw [board,raw]
  exact timing _ _ h

theorem lockLine (l : Line) (a : Bits) {k : Nat} (h : firstHigh a k) :
    (∀t<l.admit k,runLine l a t=ground t) ∧
    (∀t≤136,runLine l a (l.admit k+t)=run (shot 16) t) ∧
    (∀t<l.admit k+1224,runLine l a t (-7)=beat t) ∧
    runLine l a (l.admit k+1224) (-7)≠beat (l.admit k+1224) := by
  have z := arrives l _ h
  have d : l.admit k+1224=date (sample (l.land k)) 16 := by
    change sample (l.land k)+1224=_
    unfold date;omega
  refine ⟨fun t v => (prior (z.earlier (t:=t) v)).1,fun t v => (z.launched v).1,?_⟩
  rw [d]
  exact ⟨fun t e => z.sent.same e,z.sent.breaks⟩

theorem locked {k : Nat} (h : firstHigh (keep (Tern.signal p σ) permit) k) :
    (∀t<link.admit k,board p σ permit t=ground t) ∧
    (∀t≤136,board p σ permit (link.admit k+t)=run (shot 16) t) ∧
    (∀t<link.admit k+1224,board p σ permit t (-7)=beat t) ∧
    board p σ permit (link.admit k+1224) (-7)≠beat (link.admit k+1224) := by
  rw [board,raw]
  exact lockLine _ _ h

end Rule30.Penta.Slant.Difference.Input.Listen
