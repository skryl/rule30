import Rule30.LampStopSpoolConstraint

/-!
The twenty-cell shadow needs neither a particular ribbon nor a dummy
lane. The standard 32-cell plate forces a low-going witness 20 and
22 rays west after exactly twelve ticks. If the prefix returns there,
the initial row already exposes the answer at both positions.
-/
namespace Rule30.LampStop.Spool
open TrackSpool.Cross
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control.Seven.Edge.Sound hiding time lower
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 2500000

variable {x : Row} {f z : Int} {d : Nat}

private def tail (x : Row) (f : Int) :=
  (x f).toNat+2*(x (f+1)).toNat+4*(x (f+2)).toNat+8*(x (f+3)).toNat+16*(x (f+4)).toNat

private theorem pack (x : Row) (f : Int) : Has x f 5 (tail x f) ∧ tail x f<32 := by
  have a (i : Nat) (e : i<5) : (tail x f).testBit i=x (f+↑i) := by
    rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with rfl|rfl|rfl|rfl|rfl <;>
      unfold tail <;> (try simp only [Int.natCast_zero,Int.add_zero,Int.natCast_one]) <;>
      cases x f <;> cases x (f+1) <;> cases x (f+2) <;> cases x (f+3) <;>
      cases x (f+4) <;> decide
  refine ⟨a,?_⟩
  unfold tail
  cases x f <;> cases x (f+1) <;> cases x (f+2) <;> cases x (f+3) <;>
    cases x (f+4) <;> decide

private theorem table : ∀ a : Fin 32,
    let z := evolve (join 1 32 Shell.plate a.val) 12
    z.testBit 10=(!a.val.testBit 0) ∧ z.testBit 12=(!a.val.testBit 0) := by decide +kernel

theorem shadow (h : Has x (f-32) 32 Shell.plate) :
    run x 12 (f+12-22)=(!x f) ∧ run x 12 (f+12-20)=(!x f) := by
  obtain ⟨a,b⟩ := pack x f
  have q := table ⟨_,b⟩
  have eq : f-32+↑(32:Nat)=f := by omega
  have v := (h.append (show Has x (f-32+↑(32:Nat)) 5 (tail x f) by rwa [eq])).after
    (m:=13) 12 (by decide)
  dsimp only at q
  rw [v _ (by decide),v _ (by decide),a _ (by decide),
    show f-32+↑(12:Nat)+↑(10:Nat)=f+12-22 by omega,
    show f-32+↑(12:Nat)+↑(12:Nat)=f+12-20 by omega,Int.natCast_zero,Int.add_zero] at q
  exact q

theorem anySuffix (h : TrackSpool.Front.East x z)
    (p : Has (run x (time d)) (f-32) 32 Shell.plate) (l : z-(f-↑(time d)-22)<↑d) :
    x (f-↑(time d)-22)=(!run x (time d) f) ∧
    x (f-↑(time d)-20)=(!run x (time d) f) := by
  have a := shadow p
  have m := later d
  have eq (i : Int) (u : i≤22) :
      run x (time d+12) (f+12-i)=x (f-↑(time d)-i) := by
    rw [later,show f+12-i=z+↑(30*2^d:Nat)-(z-(f-↑(time d)-i)) by omega,
      TrackSpool.Front.returns h _ _ (by omega),show z-(z-(f-↑(time d)-i))=f-↑(time d)-i by omega]
  rwa [←run_add,eq _ (by decide),eq _ (by decide)] at a

/-- No other arrangement of useful lanes, separators or terminal
padding repairs this plate at this date, if the chosen return covers
at least 22 extra rays. -/
theorem noCommon {y : Row} (h : TrackSpool.Front.East x z) (g : TrackSpool.Front.East y z)
    (a : Has (run x (time d)) (f-32) 32 Shell.plate)
    (b : Has (run y (time d)) (f-32) 32 Shell.plate)
    (l : z-(f-↑(time d)-22)<↑d)
    (u : x (f-↑(time d)-20)=y (f-↑(time d)-20)) :
    run x (time d) f=run y (time d) f := by
  rw [(anySuffix h a l).2,(anySuffix g b l).2] at u
  exact Bool.not_inj u

end Rule30.LampStop.Spool
