import Rule30.TwoSixPilotRead

/-!
At the first compensating delay all input bits are live in the raw
rays. From there the existing six-response writer and online sweeps
operate unchanged. The reader continues to see the original pilot
on the same sites, even after the raw end marker has been replaced.
-/
namespace Rule30.Two.Six.Pilot
open Ray (Table)
open Ray.Field (Board)
open Log (Entry raw payload history dispatch)

variable {m : Nat} (p : Table m) (c : Ray.State m)

theorem delays : 0<before p c ∧ before p c≤2^(Log.input p c).length := wait_bounds _ _

theorem starts : Log.Holds (boot p c) (Ray.ROM.length m) (raw (Finite.initial c)) := by
  have h : ∀ i (l : i<(Log.input p c).length), (boot p c).read i=(Log.input p c)[i] :=
    armed (long p c)
  have e := (aligned_read h).2
  have a := full p c
  refine ⟨(calibrated_board p c).after _,a.symbols,?_,?_⟩
  · intro j u
    exact (e j (by omega)).trans (a.word _ u)
  exact (e _ (Nat.le_refl _)).trans a.endAt

theorem ready : Log.Loaded (boot p c) p (Finite.initial c) := by
  have h : ∀ i (l : i<(Log.input p c).length), (boot p c).read i=(Log.input p c)[i] :=
    armed (long p c)
  exact ⟨(aligned_read h).1,Log.valid.initial c,[],Log.closed.empty,starts p c⟩

def date (n : Nat) := before p c+Log.time (boot p c) n

theorem later (n : Nat) : date p c n<date p c (n+1) :=
  Nat.add_lt_add_left (ready p c |>.later n) _

theorem orbit (n : Nat) :
    (board p c).after (date p c n)=iterateSource dispatch (boot p c) n := by
  rw [(ready p c).physical,date,←Log.after_add]
  rfl

theorem written (n : Nat) :
    payload ((board p c).after (date p c n)) (Ray.ROM.length m)=history p (Finite.initial c) n := by
  rw [orbit]
  induction n with
  | zero => exact (starts p c).read
  | succ n ih =>
    have f := ((ready p c).trajectory n).sent.result.read
    rw [Log.next_step,f,ih,history,Log.next_step]

theorem ends (t : Nat) :
    Log.support (run (encoder.row (Log.input p c)) t) (Log.strip ((board p c).after t)) := by
  let s := board p c
  let x := s.row
  have a : Center.Edge x (14-↑s.width) := by
    have g := Ray.Field.edge (rephase (Log.input p c))
    have z : Ray.Field.left (rephase (Log.input p c))=14-↑s.width := by
      unfold s board install Ray.Field.left Ray.Field.board;dsimp only;omega
    rw [z] at g
    exact g
  have h := (calibrated_board p c).after t
  have b : Log.RightEdge (run x t) (14+↑t) := by
    refine ⟨h.high,?_⟩
    intro j l
    have z := h.empty (j-↑t) (by omega)
    change run x t (j-↑t+↑t)=false at z
    rwa [Int.sub_add_cancel] at z
  change Log.support (run x t) (Log.strip (s.after t))
  refine ⟨_,_,a.after t,b,?_⟩
  rw [show (14+↑t-(14-↑s.width-↑t):Int).toNat=(s.after t).width by
    simp only [Board.after];omega]
  unfold Log.strip
  congr 1
  funext j
  change run x t (14-↑j.val+↑t)=run x t (14+↑t-↑j.val)
  rw [show 14-↑j.val+↑t=(14+↑t-↑j.val:Int) by omega]

end Rule30.Two.Six.Pilot
