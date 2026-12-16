import Rule30.MovingReelVeto

/-! A remote answer can arm a repeating detector. Either polarity
is available. Low polarity requires just one repeated instruction.
All three station sites return as equal literal copies. -/
namespace Rule30.MovingReel
open HiddenTile.Holly.Home

def chime (b : Bool) : Program := fun k => if b=true ∧ k=0 then openStep else copyStep
def armed (b a v : Bool) := a && (v==b)
def repeatsAt (m t : Nat) := ∃k,t=markTime m+period*k
def ringing (b : Bool) := supply (chime b) 0

theorem chime.constant (k : Nat) : chime false k=copyStep := by simp [chime]

theorem chime.select (b a v : Bool) :
    (nandPins a v).advance (chime b 0)=showBit (!(armed b a v)) := by decide +revert +kernel

theorem chime.state (b a v : Bool) (k : Nat) :
    (nandPins a v).history (chime b) 0 (k+1)=showBit (!(armed b a v)) := by
  induction k with
  | zero => exact chime.select b a v
  | succ k ih =>
    rw [Register.history,Nat.zero_add,ih,show chime b (k+1)=copyStep by simp [chime],copied]

theorem chime.active (b a v : Bool) (k : Nat) :
    ((nandPins a v).history (chime b) 0 (k+1)).a=armed b a v := by
  rw [chime.state]
  cases armed b a v <;> rfl

variable {x : Row} {s : Register} {a b : Bool} {m t k : Nat}

theorem Wired.ring (g : Wired x (ringing b) m a s) :
    Station (run x (receiveTime m)) (chime b) 0 (nandPins a s.answer) := g.receive

theorem Wired.triple (g : Wired x (ringing b) m a s) (k : Nat) (i : Fin 3) :
    run x (receiveTime m+period*(k+1)) i.val=(!(armed b a s.answer)) := by
  have q := (g.ring.each (k+1)).2
  rw [chime.state] at q
  rw [run_add]
  have z (v : Bool) (j : Fin 3) :
      (pins (showBit v).a (showBit v).b (showBit v).c).testBit j.val=v := by decide +revert
  have u := q i.val i.isLt
  rw [Int.zero_add,z _ i] at u
  exact u.symm

theorem Wired.noEarly (g : Wired x (ringing b) m a s) (e : watch x t) :
    receiveTime m≤t := by
  by_cases u : t+1000≤receiveTime m
  · have q := g.repeats t u
    rw [e _ (by decide),e _ (by decide),show Nine.beat 0 11=true by decide,
      show Nine.beat 0 19=false by decide] at q
    contradiction
  apply Decidable.byContradiction
  intro h
  let v := receiveTime m+851-t
  obtain ⟨j,w⟩ := Nine.high v
  rw [←e _ (by unfold v;omega),show t+(v+j.val)=receiveTime m+(851+j.val) by unfold v;omega,
    run_add,g.ring.ready.blank] at w
  contradiction

theorem Wired.chimed (g : Wired x (ringing b) m a s) (e : watch x t) :
    repeatsAt m t ∧ armed b a s.answer=true := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (g.noEarly e)
  have w : watch (run x (receiveTime m)) u := by
    intro j l
    rw [←run_add,←Nat.add_assoc]
    exact e _ l
  obtain ⟨k,z,d⟩ := (g.ring.sounded u).mp w
  rw [chime.active] at d
  exact ⟨⟨k,by unfold moment markTime at *;omega⟩,d⟩

theorem Wired.strike (g : Wired x (ringing b) m a s) (u : repeatsAt m t)
    (l : armed b a s.answer=true) : lamp.fires (run x t) := by
  obtain ⟨k,rfl⟩ := u
  rw [show markTime m+period*k=receiveTime m+moment k by unfold moment markTime;omega,run_add]
  exact (g.ring.detect _).mpr ⟨k,rfl,(chime.active _ _ _ _).trans l⟩

theorem Wired.recurring (g : Wired x (ringing b) m a s) (t : Nat) :
    (lamp.fires (run x t) ↔ repeatsAt m t ∧ armed b a s.answer=true) ∧
    (watch x t ↔ repeatsAt m t ∧ armed b a s.answer=true) :=
  ⟨⟨fun h => g.chimed (lamp.confirmed h),fun h => g.strike h.1 h.2⟩,
    ⟨g.chimed,fun h => lamp.confirmed (g.strike h.1 h.2)⟩⟩

end Rule30.MovingReel
