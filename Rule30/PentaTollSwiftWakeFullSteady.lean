import Rule30.PentaTollSwiftWakeFullSpread

/-!
A continuous one-visit alternative for each alarm. Take one
westward step at every tick except for one hold. The same fixed
local comparisons are impossible at every step of speed one.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
set_option Elab.async false
set_option maxHeartbeats 1500000

def hold (j d t : Nat) : Int := ↑j-↑t+if t<d then 0 else 1

def testCarry (f : Nat → Int) (x : Row) (t : Nat) :=
  0<t ∧ run x t (f t)=false ∧ run x (t-1) (f (t-1))=true ∧
    run x (t-1) (f (t-1)-2)=false

def testThree (f : Nat → Int) (x : Row) (t : Nat) :=
  0<t ∧ run x t (f t)=true ∧ run x (t-1) (f (t-1))=false ∧
    run x (t-1) (f (t-1)-1)=false ∧ run x (t-1) (f (t-1)-2)=false

theorem speed (j d t : Nat) : hold j d (t+1)=hold j d t ∨
    hold j d (t+1)=hold j d t-1 := by
  unfold hold
  split <;> split <;> omega

theorem traveling (j d t : Nat) (l : 0<t) (e : t≠d) :
    hold j d t=hold j d (t-1)-1 := by
  unfold hold
  split <;> split <;> omega

theorem impossible (f : Nat → Int) (x : Row) (t : Nat)
    (g : 0<t → f t=f (t-1)-1) : ¬testCarry f x t ∧ ¬testThree f x t := by
  have law (l : 0<t) :
      run x t (f t)=localRule (run x (t-1) (f (t-1)-2))
        (run x (t-1) (f (t-1)-1)) (run x (t-1) (f (t-1))) := by
    have e := run_add x (t-1) 1
    rw [Nat.sub_add_cancel l] at e
    rw [g l,e]
    change step _ _=_
    rw [step,show f (t-1)-1-1=f (t-1)-2 by omega,Int.sub_add_cancel]
    rfl
  constructor
  · rintro ⟨l,a,b,c⟩
    rw [law l,b,c] at a
    simp [localRule] at a
  rintro ⟨l,a,b,c,d⟩
  rw [law l,b,c,d] at a
  contradiction

theorem carryHold (a b c : Bool) (t : Nat) :
    testCarry (hold 9 14) (seed a b c) t ↔ t=14 ∧ carry a b c=true := by
  by_cases e : t=14
  · subst t
    have q : testCarry (hold 9 14) (seed a b c) 14 ↔ carryAlarm (seed a b c) 14 := by
      unfold testCarry carryAlarm
      dsimp only
      rw [show hold 9 14 14=path 9 6 14 by decide,
        show hold 9 14 (14-1)=path 9 6 (14-1) by decide]
    rw [q,timing]
    simp
  exact ⟨fun q => False.elim ((impossible _ _ _ (fun l => traveling _ _ _ l e)).1 q),
    fun q => False.elim (e q.1)⟩

theorem threeHold (a b c : Bool) (t : Nat) :
    testThree (hold 28 34) (seed a b c) t ↔ t=34 ∧ a=true ∧ b=true ∧ c=true := by
  by_cases e : t=34
  · subst t
    have q : testThree (hold 28 34) (seed a b c) 34 ↔ threeAlarm (seed a b c) 34 := by
      unfold testThree threeAlarm
      dsimp only
      rw [show hold 28 34 34=path 28 2 34 by decide,
        show hold 28 34 (34-1)=path 28 2 (34-1) by decide]
    rw [q,three]
    simp
  exact ⟨fun q => False.elim ((impossible _ _ _ (fun l => traveling _ _ _ l e)).2 q),
    fun q => False.elim (e q.1)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
