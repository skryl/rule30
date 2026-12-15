import Rule30.WatchHeadCanalCadencePath

/-! One separation per input length. It covers every possible
first generated mark, including the extra turn when only the
third generator succeeds after a busy second command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence
open Compass.Pulse (Word)

def extent (k : Nat) := size k+1+7*k
def unit (k : Nat) := 2^(3*extent k)
def span (k : Nat) := 13*(2^42*unit k)
def deadline (k : Nat) := 180+129*span k

variable (k : Nat) (a b c : Bool) {n u : Nat}

theorem phaseSix : phase prog (3*turn k a b)=goal.mark := by
  apply Fin.ext
  change (3*turn k a b)/3%7=6
  unfold turn size
  omega

theorem limits :
    turn k a b+(arrival k a b c).length≤extent k+14 := by
  cases a <;> cases b <;> cases c <;>
    simp [arrival,wait,feed,ring,turn,lapSize,extent] <;> omega

theorem opens (p : Path (sender n k a b c) 0 (turn k a b) u) :
    32*u<deadline k := by
  have q := (endPoint n k a b c p).2
  have e := (Queue.range (3*turn k a b) (arrival k a b c)).2
  have l := limits k a b c
  have m : limit (3*turn k a b) (arrival k a b c)≤42+3*extent k := by
    unfold limit;omega
  have z := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) m
  rw [Nat.pow_add] at z
  unfold deadline span unit
  omega

theorem closes {v : Word} (h : 7*k≤v.length) :
    deadline k<32*cost prog (3*turn k a b) true v := by
  have m : 3*extent k≤limit (3*turn k a b+3) v := by
    unfold limit extent turn;omega
  have l := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) m
  have p := Nat.mul_le_mul_right (2^50) l
  have r := Nat.mul_le_mul_left (2^limit (3*turn k a b+3) v)
    (by decide +kernel : 2^50≤body (List.replicate 17 false))
  have e : production prog (3*turn k a b) true=List.replicate 17 false := by
    rw [production,phaseSix];rfl
  have q := Nat.two_pow_pos (3*extent k)
  rw [cost,e]
  unfold deadline span unit
  omega

theorem interval (q : yes a c) (p : Path (sender n k a b c) 0 (turn k a b) u) :
    let x := sender n k a b c
    x.Mark 7 6 (x.row u) ∧ 32*u<deadline k ∧
    ∃ d, x.RawMove (Fast.shape prog) (x.row u) d ∧
      deadline k<32*(u+d) ∧
      ∀ e, x.RawMove (Fast.shape prog) (x.row u) e → e=d := by
  intro x
  obtain ⟨v,h,l,_⟩ := positive k a b c q
  obtain ⟨e,g⟩ := endPoint n k a b c p
  have z : goal.marked (visit (arrival k a b c)) := by rw [h];exact ⟨rfl,rfl⟩
  rw [h] at g
  refine ⟨(x.mark e).mp z,opens k a b c p,_,(x.rawMove (loaded n k a b c) g _).mpr rfl,
    ?_,fun r s => (x.rawMove (loaded n k a b c) g r).mp s⟩
  have r := closes k a b l
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence
