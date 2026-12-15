import Rule30.WatchHeadCanalRun

/-! A three-cell repetition code. A damaged copy at any one of
the data sites still activates the same 16-cell pulse or locks
the receiver permanently. The proof does not vote outside the CA. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Repetition

def vote (a b c : Bool) := (a && b) || (a && c) || (b && c)
def digit (a b c : Bool) := a.toNat + 2*b.toNat + 4*c.toNat
def header (a b c : Bool) := 0x9861 + 4*digit a b c
def word (a b c : Bool) := 0x63e6e22f16 + 2^41*header a b c
def board (d : Int) (a b c : Bool) := lay d 11 (word a b c)
def sendsAt (n : Nat) := 130+129*n

variable {a b c : Bool} {d : Int} {x : Row}

theorem positions (d : Int) (a b c : Bool) :
    (board d a b c (d+44),board d a b c (d+45),board d a b c (d+46)) = (a,b,c) := by
  have k : ∀ i j l : Bool, ((word i j l).testBit 43,(word i j l).testBit 44,
    (word i j l).testBit 45)=(i,j,l) := by decide +kernel
  rw [board,show d+44=d+1+↑(43:Nat) by omega,show d+45=d+1+↑(44:Nat) by omega,
    show d+46=d+1+↑(45:Nat) by omega,upper,upper,upper]
  exact k a b c

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem checked : ∀ a b c : Bool, (if vote a b c then
      inspect sends 130 11 (word a b c) else inspect sleeps 217 11 (word a b c))=true := by
  decide +kernel

theorem launch (d : Int) (u : vote a b c=true) :
    trace (board d a b c) d 11 130 ∧ Pulse (run (board d a b c) 130) d := by
  have e := checked a b c
  rw [if_pos u] at e
  exact signal e d

theorem lock (d : Int) (u : vote a b c=false) :
    trace (board d a b c) d 11 217 ∧ Locked (run (board d a b c) 217) d (11+217) := by
  have e := checked a b c
  simp only [u,Bool.false_eq_true,↓reduceIte] at e
  obtain ⟨h,y,q,g⟩ := inspected e d
  rw [sleeps,decide_eq_true_eq] at q
  refine ⟨h,h.2,y%2^11,q,?_⟩
  intro i l
  rw [board,g,upper,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

/-- A single wrong cell within the three designated data locations. -/
def Within (v a b c : Bool) : Prop :=
  (a=v ∧ b=v) ∨ (a=v ∧ c=v) ∨ (b=v ∧ c=v)

theorem Within.recovers {v : Bool} (h : Within v a b c) : vote a b c=v := by
  cases v <;> cases a <;> cases b <;> cases c <;> simp [Within,vote] at h ⊢

theorem pulse (d : Int) (n : Nat) (h : Within true a b c) :
    First (board d a b c) (d-41*↑n) (sendsAt n) ∧
    Pulse (run (board d a b c) (sendsAt n)) (d-41*↑n) :=
  deliver (launch d h.recovers).1 (launch d h.recovers).2 n

theorem quiet (d : Int) (h : Within false a b c) : Off (board d a b c) d :=
  (lock d h.recovers).1.off (lock d h.recovers).2.forever

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Repetition
