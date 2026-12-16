import Rule30.CompassBellApertureSevenSoundPortRivet

/-! Each instruction uses two bits. The first chooses the stream
at site zero before tick 24. The second sets only the right-hand
expectation at tick 24. The two controls use disjoint coordinates.
Above the eleven-bit seam no initial conditions are needed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet

open Plan.Packed (join)

def card (a b : Bool) (t : Nat) : Bool × Bool :=
  ((if a then 0x266bffe else 0x27ad3d6 : Nat).testBit t,b && decide (t=24))

def wave (p : Feed) : Feed := fun t => card (p (t/26)).1 (p (t/26)).2 (t%26)
def rest (p : Feed) (k : Nat) : Feed := fun j => p (k+j)
def Owns (x : Row) (s : List Nat) := ∃z∈s, Has x 1 11 z

def Stage (x : Row) (p : Feed) := Aligned x (wave p) 0 ∧ Owns x (safe 0)

theorem localCard (p : Feed) {t : Nat} (h : t<26) :
    wave p t=card (p 0).1 (p 0).2 t := by
  rw [wave,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]

theorem resume (p : Feed) (t : Nat) : wave p (26+t)=wave (rest p 1) t := by
  simp only [wave,rest,show (26+t)%26=t%26 by omega,
    show (26+t)/26=1+t/26 by omega]

def image (v : Bool) (z : Nat) (a : Bool) :=
  evolve (join 1 1 v.toNat (join 1 11 z a.toNat)) 1%2^11

def Edge (s u : List Nat) (m : Bool × Bool) :=
  ∀z∈s, (m.1 || z.testBit 0)=(m.1 || m.2) ∧ ∀ a : Bool, image m.1 z a ∈ u

instance (s u : List Nat) (m : Bool × Bool) : Decidable (Edge s u m) := by
  unfold Edge
  infer_instance

private theorem literal (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i hi
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

variable {x : Row} {w : Feed} {t : Nat} {s u : List Nat}

theorem move (h : Aligned x w t) (l : Owns x s) (v : Edge s u (w t)) :
    Aligned (Rule30.step x) w (t+1) ∧ Owns (Rule30.step x) u := by
  obtain ⟨z,hz,a⟩ := l
  obtain ⟨e,f⟩ := v z hz
  refine ⟨h.step ?_,image (w t).1 z (x (1+↑(11:Nat))),f _,?_⟩
  · rw [h.mid,show x 1=z.testBit 0 from (a 0 (by decide)).symm,e]
  have d := literal x 0
  rw [h.mid] at d
  have b := (d.append (a.append (literal x _))).after (m:=11) 1 (by decide)
  intro i hi
  rw [image,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact b _ hi

theorem through (S : Nat → List Nat) (k : Nat) (h : Aligned x w t) (l : Owns x (S t))
    (v : ∀i, t≤i → i<t+k → Edge (S i) (S (i+1)) (w i)) :
    Aligned (run x k) w (t+k) ∧ Owns (run x k) (S (t+k)) := by
  induction k with
  | zero => exact ⟨h,l⟩
  | succ k ih =>
    obtain ⟨u,d⟩ := ih (fun i a b=>v i a (by omega))
    exact move u d (v _ (by omega) (by omega))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
