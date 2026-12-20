import Rule30.BobbinLogicReturnCallsPair
import Rule30.BobbinLogicReturnLatchCycle

/-! A successful stop consumes both banks. Stopping with a bank
still present leaves a two-sweep cycle. A continuing conversation
never loses its last high. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

variable {X Y : Type} (p : Agent false X) (q : Agent true Y)

theorem selector.live (r : Bool) (c : Call) : selector r c≠[] := by
  intro h
  cases r
  · have t : Drift.Sends (Scale.arrival 0 (path c)) (selector false c) (path c) [] :=
      Drift.realizes _ _ _ (Drift.arrival_size _ _)
    rw [h] at t
    have g := (Drift.Sends.empty _).1.symm.trans t.1
    exact (show Scale.arrival 0 (path c)≠path c by rcases c with ⟨_|_,_|_⟩ <;> decide) g
  have t : Drift.Sends (path c) (selector true c) (back c) [] :=
    Drift.realizes _ _ _ (by rcases c with ⟨_|_,_|_⟩ <;> rfl)
  rw [h] at t
  have g := (Drift.Sends.empty _).1.symm.trans t.1
  exact (show path c≠back c by rcases c with ⟨_|_,_|_⟩ <;> decide) g

theorem busy {s : Config X Y} (h : s.call≠none) :
    8≤ticks s ∧ (loaded p q s).ones≠[] := by
  rcases s with ⟨r,_|c,x,y⟩
  · contradiction
  constructor
  · change 8≤cost c
    rw [price]
    split <;> decide
  cases r <;> simp [loaded,attach,selector.live]

def success (s : Config X Y) :=
  s.call=none ∧ p.code s.left=[] ∧ q.code s.right=[]

theorem silent {s : Config X Y} (h : s.call=none) :
    drains (loaded p q s) ↔ success p q s := by
  rw [loaded,h,attach,success,and_iff_right h,←List.append_eq_nil_iff]
  constructor
  · intro g
    exact Classical.byContradiction (fun e =>
      Latch.forever ((p.stored s.left).idle.append (q.stored s.right).idle) e g)
  intro g
  exact ⟨0,g⟩

theorem endless {s : Config X Y} (h : ∀n,(run p q s n).call≠none) :
    ¬drains (loaded p q s) := by
  rintro ⟨n,g⟩
  have b : n≤elapsed p q s n := by
    clear g
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have a := (busy p q (h n)).1
      rw [elapsed]
      omega
  have y := Sample.eventually g (elapsed p q s n-n)
  rw [Nat.add_sub_of_le b,exactRun] at y
  exact (busy p q (h n)).2 y

theorem criterion (s : Config X Y) :
    drains (loaded p q s) ↔ ∃n,success p q (run p q s n) := by
  constructor
  · intro a
    have h : ∃n,(run p q s n).call=none := by
      apply Classical.byContradiction
      intro z
      exact endless p q (fun n d => z ⟨n,d⟩) a
    obtain ⟨n,g⟩ := h
    rw [Depth.drop _ (elapsed p q s n),exactRun] at a
    exact ⟨n,(silent p q g).mp a⟩
  rintro ⟨n,h⟩
  rw [Depth.drop _ (elapsed p q s n),exactRun]
  exact (silent p q h.1).mpr h

theorem exhaustion (s : Config X Y) :
    (∃t,line source (literal p q s) t=[]) ↔ ∃n,success p q (run p q s n) := by
  rw [Fifo.halt,installed,criterion]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls
