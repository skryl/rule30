import Rule30.DoubleTapeProbeMirrorClock

/-! A signed phase register. The position is determined by which
direction is live and the distance to the next physical zero.
Its changes at an ordinary 256-tick advance include wraparound. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
set_option Elab.async false

def reflect (r d : Nat) := if d=0 then 0 else r-d
def value (z : Memory) (k : Nat) :=
  if pin z then reflect (radix k) (wait z k) else wait z k
def move (b : Bool) (r v : Nat) :=
  if b then (if v+1=r then 0 else v+1) else (if v=0 then r-1 else v-1)

variable {z : Memory} {k n d : Nat}

theorem value.lt (z : Memory) (k : Nat) : value z k<radix k := by
  have g := wait.lt z k
  rw [value,reflect]
  split <;> first | omega | split <;> omega

theorem Valid.zero (h : Valid z) (k : Nat) : test z k=true ↔ value z k=0 := by
  have g := wait.lt z k
  rw [h.immediate,value,reflect]
  split <;> first | omega | split <;> omega

theorem Valid.until (h : Valid z) (l : d<radix k)
    (e : (n+d)%radix k=wait z k) : wait (advance z n) k=d := by
  have u := (h.clock ..).mpr e
  rw [advance.add,(h.after _).clock,Nat.mod_eq_of_lt l] at u
  exact u.symm

theorem Valid.repeat (h : Valid z) (k m : Nat) :
    wait (advance z (radix k*m)) k=wait z k := by
  apply h.until (wait.lt ..)
  rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (wait.lt ..)]

theorem Valid.phase (h : Valid z) (k n : Nat) (l : n≤radix k) :
    wait (advance z n) k=
      (if wait z k<n then wait z k+radix k-n else wait z k-n) := by
  have g := wait.lt z k
  split
  · apply h.until (by omega)
    rw [show n+(wait z k+radix k-n)=wait z k+radix k by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt g]
  apply h.until (by omega)
  rw [show n+(wait z k-n)=wait z k by omega,Nat.mod_eq_of_lt g]

theorem Valid.back (h : Valid z) (k n : Nat) (l : n<radix k)
    (e : test z k=true) :
    value (advance z n) k=(if pin z then n else reflect (radix k) n) := by
  rw [value,h.same,h.phase k n (Nat.le_of_lt l),(h.immediate _).mp e]
  unfold reflect
  cases pin z <;> simp <;> split <;> first | omega | split <;> omega

theorem Valid.one (h : Valid z) (k : Nat) :
    value (advance z 1) k=move (pin z) (radix k) (value z k) := by
  have g := wait.lt z k
  have u := radix.min k
  rw [value,h.same,h.phase k 1 (by omega),move,value]
  unfold reflect
  cases pin z <;> simp only [Bool.false_eq_true,if_false,if_true]
    <;> repeat first | omega | split

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
