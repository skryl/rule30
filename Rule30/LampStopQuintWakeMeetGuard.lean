import Rule30.LampStopQuintWakeMeetFalse

/-!
The all-time one-column detector. Observe the eleven-bit word from
the beginning of the run. The only free parameter of the western
closing patch is a public date. No bit of the incoming result is
used to prepare the patch.
-/
namespace Rule30.LampStop.Quint.Wake.Meet.Filter
open Grid.Revisit.ClockRail
open HiddenTile (Strip)
open Ruler (frame)
open HiddenTile.Restart (under realized)
set_option Elab.async false
set_option maxHeartbeats 22000000
set_option maxRecDepth 20000

variable {x y : Row} {b c : Bool} {i : Index} {m t r : Nat} {j : Int}
open HiddenTile.Restart (Past Bar)
variable {T : Nat}

theorem AtPort.accept (h : AtPort x T true) :
    hit (fun t => run (close T x) t 0) (T+172) := by
  intro i
  dsimp only
  rw [front (by unfold cutoff;omega),Nat.add_assoc,h.observed (by omega)]
  exact on i

theorem AtPort.tail (h : AtPort x T false) (u : Nat) :
    run (close T x) (T-12+u) 0=wave u := by
  have z := h.space
  rw [wave]
  split
  · rw [front (by unfold cutoff;omega),h.clock _ (by omega),
      Beat.normal,Beat.normal,show (T-12+u)%12=u%12 by have := h.phase;omega]
  split
  · rw [front (by unfold cutoff;omega),show T-12+u=T+(u-12) by omega,h.observed (by omega)]
  exact h.fixed (by unfold cutoff;omega)

theorem AtPort.reject (h : AtPort x T false) : ¬rings (close T x) := by
  rintro ⟨t,g⟩
  have z := h.space
  by_cases l : t<T-12
  · apply still t
    intro i
    have e := g i
    dsimp only at e
    rwa [front (by unfold cutoff;omega),h.clock _ (by omega)] at e
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  apply never u
  intro i
  have e := g i
  dsimp only at e
  rwa [Nat.add_assoc,h.tail] at e

theorem AtPort.signal (h : AtPort x T c) : rings (close T x) ↔ c=true := by
  cases c
  · exact iff_of_false h.reject (by decide)
  exact iff_of_true ⟨_,h.accept⟩ rfl

theorem detect (h : Ready x r m true c) : rings (close (r+180*m) x) ↔ c=true :=
  (present h).signal

theorem exterior (x : Row) (T : Nat) : Past (close T x) (-4*↑(cutoff T)) := by
  have p : Past Beat.Gate.wall 0 := fun _ _ => rfl
  intro i l
  rw [close,if_pos (by omega)]
  exact p.underneath (j:=0) (by omega) (drive T) (cutoff T) i (by omega)

def translated (x : Row) (j : Int) (m : Nat) : Row := fun i => x (j-60*↑m+i)
theorem transport (h : Pair (run x r) j true c) (e : r%12=0) (l : 5*r+16≤60*m) :
    Ready (translated x j m) r m true c := by
  have q (t : Nat) : run (translated x j m) t=translated (run x t) j m := by
    induction t with
    | zero => rfl
    | succ t ih =>
      funext z
      rw [run,ih,step,translated,translated,translated,translated,run,step,
        show j-60*↑m+(z-1)=j-60*↑m+z-1 by omega,show j-60*↑m+(z+1)=j-60*↑m+z+1 by omega]
  refine ⟨?_,l,e⟩
  rw [q]
  constructor
  · intro u k p
    rw [translated,show j-60*↑m+(60*↑m-60*(↑u+1)+↑k)=j-60*(↑u+1)+↑k by omega]
    exact h.1 u k p
  intro k p
  rw [translated,show j-60*↑m+(60*↑m+↑k)=j+↑k by omega]
  exact h.2 k p

theorem receive (h : Pair (run x r) j true c) (e : r%12=0) (l : 5*r+16≤60*m) :
    rings (close (r+180*m) (translated x j m)) ↔ c=true := detect (transport h e l)

end Rule30.LampStop.Quint.Wake.Meet.Filter
