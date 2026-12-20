import Rule30.BobbinLogicTailCycle

/-!
A constraint on the terminal words of a returning echo block. While
the incoming phase is one, leading 2 persists and 4 and 34 alternate.
The first push converts all three into a leading 2. The cycle would
then multiply a nonempty initial run by 25 on every return.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Prefix
open Action (below)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 12000

def caught (w : Tape) := ∃z, w=2::z ∨ w=4::z ∨ w=3::4::z

variable {w : Tape} {a : Block} {u : Program}

theorem step (h : caught w) : caught (send 1 w).ones := by
  obtain ⟨z,rfl|rfl|rfl⟩ := h
  · exact ⟨(send 1 z).ones, Or.inl rfl⟩
  · exact ⟨(send 1 z).ones, Or.inr (Or.inr rfl)⟩
  exact ⟨0::(send 2 z).ones, Or.inr (Or.inl rfl)⟩

theorem hold (h : caught w) (n : Nat) : caught (below w (idle n)) := by
  induction n generalizing w with
  | zero => exact h
  | succ n ih => exact ih (step h)

theorem four : Sends jump [4]
    [3,3,0,4,4,4,4,4,4,3,0,3,4,4,4,2,3,0,4,1,2,1,0,0,4,4,4,4,4,4,4,4,4,4,4,1,1]
    (Reel.ticks 2 5) := by
  apply Reel.sound
  decide +kernel

theorem both : Sends jump [3,4]
    [4,3,4,4,4,4,4,4,4,3,4,3,4,4,4,2,3,1,0,1,0,1,2,3,4,4,4,4,4,4,4,4,4,4,4,1,2]
    (Reel.ticks 2 10) := by
  apply Reel.sound
  decide +kernel

theorem converted {k q : Tape} {n : Nat} (z : Tape)
    (h : Sends jump k q (Reel.ticks 2 (n+1))) :
    ∃v,below (k++z) jump = 2::v := by
  rw [below.product,h.2]
  exact ⟨Reel.ticks 2 n ++ below z (Action.act k jump),rfl⟩

theorem convert (h : caught w) : ∃z,below w jump = 2::z := by
  obtain ⟨z,rfl|rfl|rfl⟩ := h
  · rw [show (2::z : Tape)=[2]++z by rfl]
    exact converted z five
  · rw [show (4::z : Tape)=[4]++z by rfl]
    exact converted z four
  rw [show (3::4::z : Tape)=[3,4]++z by rfl]
  exact converted z both

def route := (idle 87 ++ jump) ++ jump ++ [1]

theorem returns (h : Echoes a u) : below a.test.last route = a.test.last :=
  (((h.1 true).2).thenRun ((h.2 true).2)).2

theorem grows (n : Nat) :
    below (Reel.ticks 2 n) route = Reel.ticks 2 (25*n) := by
  -- The six phases of the pulse are already counted in the 87.
  have z := (Reel.copies (fixed 81) n).thenRun (Tail.pushes true 0 2 n)
  exact z.2

def Starts (v : Tape) (n : Nat) := ∃z, v=Reel.ticks 2 n++z

theorem more (h : Echoes a u) {n : Nat} (b : Starts a.test.last n) :
    Starts a.test.last (25*n) := by
  obtain ⟨z,e⟩ := b
  have r := returns h
  rw [e,below.product,grows] at r
  rw [e]
  exact ⟨_,r.symm⟩

theorem excludes (h : Echoes a u) : ¬Starts a.test.last 1 := by
  intro w
  have g (n : Nat) : ∃k,n<k ∧ Starts a.test.last k := by
    induction n with
    | zero => exact ⟨1,by decide,w⟩
    | succ n ih =>
      obtain ⟨k,l,b⟩ := ih
      exact ⟨25*k,by omega,more h b⟩
  obtain ⟨k,l,z,e⟩ := g a.test.last.length
  rw [e,List.length_append,Reel.ticks_size] at l
  omega

theorem endOfRun (h : Echoes a u) : ¬caught (below a.test.last (idle 87)) := by
  intro c
  obtain ⟨z,q⟩ := convert c
  have g := returns h
  rw [route,below.append,below.append,below.append,q] at g
  apply excludes h
  change ∃v,a.test.last=[2]++v
  rw [←g]
  rw [show (2::z : Tape)=[2]++z by rfl]
  rw [below.product,five.2,below.product,show ([1]:Tape)=idle 1 by rfl,(Reel.copies (fixed 1) 5).2]
  exact ⟨_,rfl⟩

theorem avoids (h : Echoes a u) (n : Nat) (l : n≤87) :
    ¬caught (below a.test.last (idle n)) := by
  intro t
  apply endOfRun h
  rw [show idle 87=idle n++idle (87-n) by
    rw [idle,idle,idle,List.replicate_append_replicate,Nat.add_sub_of_le l],below.append]
  exact hold t _

theorem live (h : Echoes a u) : a.test.last≠[] := by
  have z : Action.act a.test.last (idle 81) = finalPhase true 0 := (h.1 true).2.1
  intro e
  rw [e,Action.none] at z
  exact (show idle 81≠finalPhase true 0 by decide) z

theorem active (h : Echoes a u) (n : Nat) (l : n≤87) :
    below a.test.last (idle n) ≠ [] := by
  intro e
  have r := returns h
  have z : route = idle n ++ (idle (87-n) ++ jump ++ jump ++ [1]) := by
    rw [route,show idle 87=idle n++idle (87-n) by
      rw [idle,idle,idle,List.replicate_append_replicate,Nat.add_sub_of_le l]]
    simp only [List.append_assoc]
  rw [z,below.append,e,(Sends.empty _).2] at r
  exact live h r.symm

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Prefix
