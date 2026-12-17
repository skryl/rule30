import Rule30.PentaTollSwiftWakeFullReset

/-!
The same fixed four taps after one diagnostic change. When the
answer was two, suppressing the carry creates exactly one positive,
one tick later. When the answer was three, that same action prevents
all further positives. The observer is unchanged.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
open Clock Carrier
set_option Elab.async false
set_option maxHeartbeats 1700000

def hit (x y : Row) (t : Nat) :=
  let i : Int := ↑(lane 28 2 t)
  let j : Int := ↑(lane 28 2 (t+1))
  y j=true ∧ x i=false ∧ x (i-1)=false ∧ x (i-2)=false

def changedAlarm (a b c : Bool) (n d : Nat) :=
  let z := change a b c n
  hit (ray z d) (ray z (d+1)) (time n+d)

theorem sameAlarm (x : Row) (t : Nat) :
    hit (ray x t) (ray x (t+1)) t ↔ threeAlarm x (t+1) := by
  dsimp only [hit,threeAlarm,path,ray]
  rw [Nat.add_sub_cancel,show (↑(lane 28 2 t):Int)-1-↑t= ↑(lane 28 2 t)-↑t-1 by omega,
    show (↑(lane 28 2 t):Int)-2-↑t= ↑(lane 28 2 t)-↑t-2 by omega]
  exact ⟨fun e => ⟨by omega,e⟩,And.right⟩

theorem sameInputs {x y u v : Row} (a : Agree 29 x u) (b : Agree 29 y v) (t : Nat) :
    hit x y t ↔ hit u v t := by
  dsimp only [hit]
  rw [b _ (by unfold lane;split <;> omega),a _ (by unfold lane;split <;> omega),
    a _ (by unfold lane;split <;> omega),a _ (by unfold lane;split <;> omega)]

theorem ordinary (x : Row) (t d : Nat) (h : lane 28 2 (t+1)=lane 28 2 t) :
    ¬hit (ray x d) (ray x (d+1)) t := by
  rintro ⟨e,u,v,w⟩
  rw [advance,h,w,v,u] at e
  contradiction

theorem immediate (a b c : Bool) (n : Nat) :
    changedAlarm a b c n 0 ↔ carry a b c=true ∧ sum a b c=false := by
  have l : lane 28 2 (time n)=29 := by
    rw [lane,if_pos (by unfold time;omega)]
  have m : lane 28 2 (time n+1)=28 := by
    rw [lane,if_neg (by unfold time;omega)]
  have k : ∀ a b c : Bool,(state a b c).testBit 26=carry a b c := by decide +kernel
  have u := k a b c
  rw [repeated a b c n 26 (by decide)] at u
  obtain ⟨p,v⟩ := single a b c n
  obtain ⟨_,z,s⟩ := output a b c n
  change ray (seed a b c) (time n) 26=carry a b c at u
  dsimp only [changedAlarm,hit]
  simp only [Nat.add_zero]
  rw [l,m,show 1=0+1 by rfl,advance,
    show ray (change a b c n) 0=change a b c n by funext i;simp [ray,run],
    show (↑(28:Nat):Int)-2=26 by decide,show (↑(28:Nat):Int)-1=27 by decide,
    show (↑(29:Nat):Int)-2=27 by decide,show (↑(29:Nat):Int)-1=28 by decide,
    show (↑(28:Nat):Int)=28 by decide,show (↑(29:Nat):Int)=29 by decide,
    v 26 (by decide),p,v 28 (by decide),v 29 (by decide),u,z,s]
  cases carry a b c <;> cases sum a b c <;> decide

theorem later (a b c : Bool) (n d : Nat) (l : 0<d) :
    ¬changedAlarm a b c n d := by
  by_cases e : d=1
  · subst d
    exact ordinary _ _ _ (by unfold lane time;split <;> split <;> omega)
  rw [changedAlarm,sameInputs (preserved a b c n d (by omega))
    (preserved a b c n (d+1) (by omega)),←Nat.add_assoc,sameAlarm,reference]
  rw [three]
  have q : ∀ a b c : Bool,
      let r := clearInput a b c
      ¬(r.1=true ∧ r.2.1=true ∧ r.2.2=true) := by decide +kernel
  exact fun g => q a b c g.2.2

theorem effect (a b c : Bool) (n d : Nat) :
    changedAlarm a b c n d ↔ d=0 ∧ carry a b c=true ∧ sum a b c=false := by
  by_cases h : d=0
  · subst d;rw [immediate];simp
  exact ⟨fun e => False.elim (later a b c n d (by omega) e),
    fun e => False.elim (h e.1)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
