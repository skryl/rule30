import Rule30.CompassGrowthCounterStoredClock

/-!
The same countdown continues at a bit intervention. The very first
sample is a post-write observation with the timer already at zero.
Later alarms are exact for all instructions of the selected branch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock
open Ruler (frame)
open Scale.Fresh (Ready)

variable {k : Nat} {p : Program k} {c : State k} {u : Window} {s : Nat → Crop}

theorem complete (h : Live p c u) (a : Top u.data) (b : Bool) :
    let v := write (post u) b
    Ready v.data (-↑v.width) ∧ Top v.data := by
  change Ready (set u b).data (-↑(set u b).width) ∧ Top (set u b).data
  rw [h.setBit]
  have g := (Holds.select h b).1
  have l := (Holds.inside h).2
  refine ⟨g,?_,g.high⟩
  change replace (frame u.data 1) _ _ _=_
  rw [replace,if_neg (by omega)]
  exact (a.after 1).1

theorem continuation (h : Live p c u) (a : Top u.data) (b : Bool)
    (r : Motion s (write (post u) b).data) (t : Nat) :
    let v := write (post u) b
    let y := move v
    fire s 0 t=true ↔
      (t=0 ∧ Two.stopped p c ∧ b=true) ∨
      ∃ n, t=date (jump v) y n ∧ Two.stopped p (source p (update p c b) n) := by
  let v := write (post u) b
  obtain ⟨g,j⟩ := complete h a b
  obtain ⟨_,_,_,z,l,d⟩ := h.selected b
  obtain ⟨_,_,e,f⟩ := observe (r 0) j g (Ruler.origin _).symm
  by_cases q : t=0
  · subst t
    have y : ¬∃ n, 0=date (jump v) (move v) n ∧
        Two.stopped p (source p (update p c b) n) := by
      rintro ⟨n,w,_⟩
      unfold date at w
      omega
    dsimp only
    rw [fire,e,remaining,Bool.and_eq_true,or_iff_left y]
    exact ⟨fun b0 => ⟨rfl,z.mp b0.2⟩,fun t0 => ⟨rfl,z.mpr t0.2⟩⟩
  dsimp only
  rw [or_iff_right (by intro a0;exact q a0.1),fire,reloaded s f t (by omega)]
  exact all_ticks d r j (g:=jump v) rfl t

def shift (x : Row) (d : Nat) : Row := fun i => x (i-↑d)

theorem shifted (x : Row) (d t : Nat) :
    run (shift x d) t=shift (run x t) d := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih,run]
    funext i
    simp only [shift,step]
    rw [show i-1-↑d=i-↑d-1 by omega,show i+1-↑d=i-↑d+1 by omega]

theorem Stream.shifted {x : Row} {d : Nat} (h : Stream s (shift x d)) :
    Motion s x := by
  intro t
  refine ⟨d+t,?_⟩
  have e : (fun i => frame x t (i-↑(d+t:Nat)))=run (shift x d) t := by
    rw [Clock.shifted]
    funext i
    simp only [frame,shift]
    rw [show i-↑(d+t:Nat)+↑t=i-↑d by omega]
  rw [e]
  exact h t

def after (s : Nat → Crop) (t : Nat) := fun n => s (t+n)

theorem tail {r t : Nat} (h : remaining s r t=0) (n : Nat) :
    fire s r (t+n)=fire (after s t) 0 n := by
  have f : remaining s r (t+n)=remaining (after s t) 0 n := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [←Nat.add_assoc,remaining,ih]
      rfl
  rw [fire,f];rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock
