import Rule30.WatchHeadCanalLaneInstall

/-! The alarm reads the pair 01 at absolute sites zero and one,
on every tick beginning at installation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane

def wait (m n : Nat) := 24+129*distance m n
def report (m n : Nat) := T m+wait m n

variable (m n : Nat)

theorem noPrelude (b : Bool) (t : Nat) (l : t≤T m) :
    ¬Watched.alarm.fires (run (board m n b) t) := Latch.before (rear m n b) t l

theorem first :
    Watched.Control.First (board m n true) (report m n) ∧
    Pulse (run (board m n true) (report m n)) 0 := by
  have h : Gate (run (board m n true) (T m)) (site (distance m n)) 0xa23 := landing m n true
  obtain ⟨a,b⟩ := h.dispatch (distance m n)
  obtain ⟨q,u⟩ := fires a
  rw [←run_add,site,Int.sub_self] at b
  refine ⟨⟨by rw [report,run_add];exact q,?_⟩,b⟩
  intro t l
  by_cases v : t≤T m
  · exact noPrelude m n true t v
  rw [show t=T m+(t-T m) by omega,run_add]
  exact u _ (by unfold report wait at l;omega)

theorem silence : ¬Watched.alarm.eventually (board m n false) := by
  rintro ⟨t,q⟩
  by_cases v : t≤T m
  · exact noPrelude m n false t v q
  rw [show t=T m+(t-T m) by omega,run_add] at q
  have h : Gate (run (board m n false) (T m)) (site (distance m n)) 0xa3e := landing m n false
  exact absent h.sleep ⟨_,q⟩

theorem result (b : Bool) : Watched.alarm.eventually (board m n b) ↔ b=true := by
  cases b
  · exact iff_of_false (silence m n) (by decide)
  exact iff_of_true ⟨_,(first m n).1.1⟩ rfl

theorem decision (b : Bool) :
    let x := run (board m n true) (T m)
    let y := trial x (station m n+13) b
    (Watched.alarm.eventually y ↔ b=true) ∧
    (b=true → Watched.Control.First y (wait m n)) := by
  intro x y
  have h : Gate x (site (distance m n)) 0xa23 := landing m n true
  cases b
  · exact ⟨iff_of_false (absent h.cut) (by decide),fun e => False.elim (Bool.false_ne_true e)⟩
  have e : x (station m n+13)=true := by
    have p := (endpoints (surface m n) m).2.2.1
    rw [root,Int.sub_add_cancel] at p
    exact p
  have g : y=x := by
    funext i
    rw [show y=trial x (station m n+13) true from rfl,trial]
    split
    · rename_i s;rw [s,e]
    rfl
  rw [g]
  have q := fires (h.dispatch (distance m n)).1
  exact ⟨iff_of_true ⟨_,q.1⟩ rfl,fun _ => q⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
