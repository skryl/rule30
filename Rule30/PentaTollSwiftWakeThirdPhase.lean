import Rule30.PentaTollSwiftWakeThirdSource

/-!
At the new separator the next column integrates the forcing
word. Only one phase bit is free. Its eastern neighbor locks
high, so the next two columns copy the complement and apply NOR.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
open ZeroReturn Carrier
set_option Elab.async false
set_option maxHeartbeats 2300000

def mode (x : Row) := !ray x 16846960 842463
def channel (e : Bool) (t : Nat) := (lane 40 84282361350).bit t ^^ !e
def high (e : Bool) (t : Nat) := !channel e (t+39)

def Aligned (y : Nat → Row) (e : Bool) (s : Nat) :=
  ∀ t,s≤t →
    y t 91=(lane 20 63550).bit t ∧ y t 114=(lane 20 1006632).bit t ∧
    y t 842461=(lane 20 107781).bit t ∧ y t 842462=false ∧
    y t 842463=channel e t ∧ y t 842464=true ∧
    y (t+1) 842465=(!y t 842463) ∧
    y (t+1) 842466=(!(y t 842465 || y t 842466))

variable {x : Row} {t : Nat}

theorem rule (e : Bool) (t : Nat) :
    channel e (t+1)=((lane 20 107781).bit t ^^ channel e t) := by
  have table : ∀ e : Bool,∀ k : Fin 40,
      channel e (k.val+1)=((lane 20 107781).bit k.val ^^ channel e k.val) := by decide +kernel
  have h := table e ⟨t%40,by omega⟩
  simp only [channel,lane,Nat.mod_mod,show t%40%20=t%20 by omega,
    show (t%40+1)%40=(t+1)%40 by omega] at h ⊢
  exact h

theorem Settled.saved (g : Settled x) (l : 16846960≤t) :
    ray x t 842463=channel (mode x) t := by
  induction l with
  | refl =>
    rw [channel,show (lane 40 84282361350).bit 16846960=false by decide,mode]
    simp
  | @step t l ih =>
    rw [advance,rule,show (842463:Int)-2=842462-1 by decide,
      show (842463:Int)-1=842462 by decide,g.2.2.1 t l,g.2.2.2 t l,ih]
    simp [localRule,nil]

theorem Settled.wall (g : Settled x) (l : 16846981≤t) :
    ray x t 842464=true := by
  have turn (k : Nat) (a : 16846960≤k) :
      ray x (k+1) 842464=(ray x k 842463 || ray x k 842464) := by
    rw [advance,show (842464:Int)-2=842462 by decide,g.2.2.2 _ a]
    simp [nil,localRule]
  have step (k : Nat) (a : 16846960≤k) (p : ray x k 842463=true) (r : k<t) :
      ray x t 842464=true := by
    have after (d : Nat) : ray x (k+1+d) 842464=true := by
      induction d with
      | zero => rw [Nat.add_zero,turn _ a,p,Bool.true_or]
      | succ d ih => rw [←Nat.add_assoc,turn _ (by omega),ih,Bool.or_true]
    simpa [show k+1+(t-(k+1))=t by omega] using after (t-(k+1))
  by_cases h : ray x (t-21) 842463=true
  · exact step _ (by omega) h (by omega)
  apply step (t-21+20) (by omega) _ (by omega)
  rw [g.flip (by omega),Bool.eq_false_iff.mpr h]
  rfl

theorem Settled.aligned (g : Settled x) : Aligned (ray x) (mode x) 16846981 := by
  intro t l
  refine ⟨g.1 t (by omega),g.2.1 t (by omega),g.2.2.1 t (by omega),
    g.2.2.2 t (by omega),g.saved (by omega),g.wall l,?_,?_⟩
  · rw [advance,show (842465:Int)-1=842464 by decide,g.wall l]
    simp [localRule]
  rw [advance,show (842466:Int)-2=842464 by decide,g.wall l]
  simp [localRule]

theorem Aligned.copied {y e s} (g : Aligned y e s) (l : s<t) : y t 842465=high e t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  have z := g k (by omega)
  rw [z.2.2.2.2.2.2.1,z.2.2.2.2.1,high,show k+1+39=k+40 by omega]
  simp [channel,Word.period]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
