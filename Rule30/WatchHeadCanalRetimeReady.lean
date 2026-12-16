import Rule30.WatchHeadCanalRetimeCheck

/-! At the later possible arrival, the row contains either a
fresh packet or the prefix of one that entered 13 ticks earlier. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
open Packet

def Ready (x : Row) (d : Int) (a : Bool) :=
  Lower x (d-41) 12 ∧ (beginStage a).holds x (d-41)

variable {x : Row} {b d : Int} {t : Nat} {s : Stage} {ds : List Stage}

theorem present (h : Lower x b t) (w : s.holds x b) (c : check t s ds=true)
    (i : Nat) (l : i≤ds.length) :
    ∃e,(s::ds)[i]?=some e ∧ e.holds (run x i) b := by
  induction ds generalizing i x t s with
  | nil =>
    rw [show i=0 by simpa using l]
    exact ⟨_,rfl,w⟩
  | cons e es ih =>
    cases i with
    | zero => exact ⟨_,rfl,w⟩
    | succ i =>
      rw [check,Bool.and_eq_true] at c
      obtain ⟨_,r,k⟩ := Stage.advance h w c.1
      obtain ⟨z,u,v⟩ := ih r k c.2 i (by simpa using l)
      rw [show i+1=1+i by omega,run_add]
      exact ⟨z,by rw [Nat.add_comm];exact u,v⟩

theorem fresh (p : Pulse x d) : Ready x d true := ⟨p.1.west,p.ready⟩

theorem aged (p : Pulse x d) : Ready (run x 13) d false := by
  refine ⟨(p.transfer.1.1 13 (by decide)).1.phase (by decide),?_⟩
  obtain ⟨e,f,g⟩ := present p.1.west p.ready crossed 13 (by rw [width];decide)
  have z : (start::crossing)[13]?=some (beginStage false) := rfl
  rw [z,Option.some.injEq] at f
  rwa [f]

theorem onPair (x : Row) (b : Int) (j : Nat) : hit (low x b j) b ↔ hit x b := by
  unfold hit low
  rw [if_neg (by omega),if_neg (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
