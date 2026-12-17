import Rule30.PentaTollSwiftWakeFullAlarm

/-!
For all dates the first alarm recognizes a carry. Its onset at tick
six means an incoming carry was propagated. Onset at tick fourteen
means the two operands themselves generated a carry. The second
alarm detects both answer bits high at every visit starting at 34.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
open Clock Carrier
set_option Elab.async false
set_option maxHeartbeats 1800000

theorem periodic (a b c : Bool) (t : Nat) (h : 34≤t) :
    scan (seed a b c) (t+8)=scan (seed a b c) t := by
  have now := (period a b c).later (t:=t) (by omega)
  have pre := (period a b c).later (t:=t-1) (by omega)
  have l (j q t : Nat) : lane j q (t+8)=lane j q t := by
    rw [lane,lane,show (t+8)%8=t%8 by omega]
  dsimp only [scan,readings]
  rw [show t+8-1=t-1+8 by omega,l,l,l,l,decide_eq_true (by omega : 0<t+8),
    decide_eq_true (by omega : 0<t),now _ (by unfold lane;split <;> omega),
    pre _ (by unfold lane;split <;> omega),pre _ (by unfold lane;split <;> omega),
    now _ (by unfold lane;split <;> omega),pre _ (by unfold lane;split <;> omega),
    pre _ (by unfold lane;split <;> omega),pre _ (by unfold lane;split <;> omega)]

theorem all (a b c : Bool) (t : Nat) : scan (seed a b c) t=expected a b c t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases s : t<42
    · exact prelude a b c t s
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show 8≤t by omega)
    rw [Nat.add_comm] at e
    subst t
    rw [periodic a b c r (by omega),ih r (by omega),expected,expected,
      show (r+8)%8=r%8 by omega,decide_eq_false (by omega : ¬r+8=6),
      decide_eq_false (by omega : ¬r=6)]
    simp [show 14≤r by omega,show 14≤r+8 by omega,show 34≤r by omega,
      show 34≤r+8 by omega]

theorem timing (a b c : Bool) (t : Nat) :
    carryAlarm (seed a b c) t ↔ (t=6 ∧ (a ^^ b)=true ∧ c=true) ∨
      (14≤t ∧ t%8=6 ∧ carry a b c=true) := by
  rw [(operational _ _).1,all]
  simp [expected,and_assoc]

theorem three (a b c : Bool) (t : Nat) :
    threeAlarm (seed a b c) t ↔ 34≤t ∧ t%8=2 ∧ a=true ∧ b=true ∧ c=true := by
  rw [(operational _ _).2,all]
  simp [expected,and_assoc]

theorem visits (a b c : Bool) (n : Nat) :
    threeAlarm (seed a b c) (time n) ↔
      ray (seed a b c) (time n) 27=true ∧ ray (seed a b c) (time n) 29=true := by
  obtain ⟨u,_,v⟩ := output a b c n
  rw [three,u,v]
  have h : 34≤time n := by unfold time;omega
  have m : time n%8=2 := by unfold time;omega
  simp only [h,m,true_and]
  cases a <;> cases b <;> cases c <;> decide

theorem late (a b c : Bool) (n : Nat) :
    (∃ t,n≤t ∧ carryAlarm (seed a b c) t) ↔ carry a b c=true := by
  constructor
  · rintro ⟨t,_,h⟩
    rcases (timing a b c t).mp h with ⟨_,u,w⟩|⟨_,_,s⟩
    · simp [carry,u,w]
    exact s
  intro h
  exact ⟨14+8*n,by omega,(timing a b c _).mpr (.inr ⟨by omega,by omega,h⟩)⟩

theorem lateThree (a b c : Bool) (n : Nat) :
    (∃ t,n≤t ∧ threeAlarm (seed a b c) t) ↔ a=true ∧ b=true ∧ c=true := by
  constructor
  · rintro ⟨t,_,h⟩
    exact ((three _ _ _ _).mp h).2.2
  intro h
  exact ⟨34+8*n,by omega,(three a b c _).mpr ⟨by omega,by omega,h⟩⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
