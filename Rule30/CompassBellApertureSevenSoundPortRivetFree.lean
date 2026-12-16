import Rule30.CompassBellApertureSevenSoundPortRivetLoop

/-! The high western clock can handle any eastern input after a
single separating zero. Only seven bits are retained in the proof
of admission. The next bit can take either value at every tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Free
open Plan.Packed (join)

def Entry (x : Row) := Aligned x (wave Loop.high) 0 ∧ x 1=false

def check (a b : Bool) := a || !b
def ask (x : Row) := check (x 1) (x 3)

def pair (z : Nat) := check (z.testBit 0) (z.testBit 2)
def low (x : Row) := Plan.Packed.pack (fun i => x (1+↑i)) 7
def Holds (x : Row) (s : Nat) := s.testBit (low x)=true

theorem record (x : Row) : Has x 1 7 (low x) := by
  intro i hi
  simp [low,Plan.Packed.pack_bit,hi]

theorem bound (x : Row) : low x < 128 := Plan.Packed.pack_lt _ _

theorem sample (x : Row) : pair (low x)=ask x := by
  rw [pair,ask,record x 0 (by decide),record x 2 (by decide)]
  rfl

theorem unique {x : Row} {z : Nat} (h : Has x 1 7 z) : low x=z%2^7 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<7
  · rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,record x i hi,h i hi]
  · rw [Nat.testBit_mod_two_pow]
    simp [low,Plan.Packed.pack_bit,hi]

def output (v : Bool) (z : Nat) (a : Bool) :=
  evolve (join 1 1 v.toNat (join 1 7 z a.toNat)) 1%2^7

def Valid (s u : Nat) (m : Bool × Bool) :=
  ∀ z : Fin 128, s.testBit z.val=true →
    (m.1 || z.val.testBit 0)=(m.1 || m.2) ∧
      ∀a : Bool, u.testBit (output m.1 z.val a)=true

instance (s u : Nat) (m : Bool × Bool) : Decidable (Valid s u m) := by
  unfold Valid
  infer_instance

private theorem single (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i hi
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

variable {x : Row} {t s u : Nat}

theorem progress (h : Aligned x (wave Loop.high) t) (l : Holds x s)
    (v : Valid s u (wave Loop.high t)) :
    Aligned (Rule30.step x) (wave Loop.high) (t+1) ∧ Holds (Rule30.step x) u := by
  obtain ⟨e,f⟩ := v ⟨_,bound x⟩ l
  refine ⟨h.step ?_,?_⟩
  · rw [h.mid,show x 1=(low x).testBit 0 from (record x 0 (by decide)).symm]
    exact e
  have d := single x 0
  rw [h.mid] at d
  have b := (d.append ((record x).append (single x _))).after (m:=7) 1 (by decide)
  change Holds (run x 1) u
  rw [Holds,unique b]
  exact f _

theorem span (S : Nat → Nat) (k : Nat)
    (h : Aligned x (wave Loop.high) t) (l : Holds x (S t))
    (v : ∀i, t≤i → i<t+k → Valid (S i) (S (i+1)) (wave Loop.high i)) :
    Aligned (run x k) (wave Loop.high) (t+k) ∧ Holds (run x k) (S (t+k)) := by
  induction k with
  | zero => exact ⟨h,l⟩
  | succ k ih =>
    obtain ⟨u,d⟩ := ih (fun i a b=>v i a (by omega))
    exact progress u d (v _ (by omega) (by omega))

end Free

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
