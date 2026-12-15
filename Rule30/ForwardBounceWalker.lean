import Rule30.CompassQueueLaunch

/-!
The timing head has three movements besides holding still. Its
only spatial test is coincidence with the origin. A leg follows
the first strictly later bell. A home run ignores every bell.
Times and coordinates index executions, and no branch tests their
numerical values except for coincidence.
-/
namespace Rule30.ForwardBounce

abbrev Bells := Nat → Prop

inductive Until (B : Bells) (v : Int) : Nat → Int → Nat → Int → Prop
  | stop {t x} : B t → Until B v t x t x
  | next {t x u y} : ¬B t → Until B v (t+1) (x+v) u y → Until B v t x u y

def Leg (B : Bells) (v : Int) (t : Nat) (x : Int) (u : Nat) (y : Int) :=
  Until B v (t+1) (x+v) u y

inductive Home : Nat → Int → Nat → Prop
  | stop {t} : Home t 0 t
  | next {t x u} : x≠0 → Home (t+1) (x+16) u → Home t x u

def Align (B : Bells) (t u : Nat) :=
  ∃ a x c z, Leg B 16 t 0 a x ∧ Leg B (-16) a x c z ∧ Home c z u

def lowerSpeed (b : Bool) : Int := if b then -11 else -10

def Write (B : Bells) (b : Bool) (t u : Nat) :=
  ∃ a x c y e z, Leg B 16 t 0 a x ∧ Leg B (lowerSpeed b) a x c y ∧
    Leg B 0 c y e z ∧ Home e z u

variable {B : Bells} {x y z v : Int} {t u r : Nat} {b : Bool}

theorem Until.unique (h : Until B v t x u y) (g : Until B v t x r z) :
    u=r ∧ y=z := by
  induction h generalizing r z with
  | stop h =>
    cases g with
    | stop => exact ⟨rfl,rfl⟩
    | next k _ => exact False.elim (k h)
  | next h _ ih =>
    cases g with
    | stop k => exact False.elim (h k)
    | next _ g => exact ih g

theorem Leg.unique (h : Leg B v t x u y) (g : Leg B v t x r z) :
    u=r ∧ y=z := Until.unique h g

theorem Home.unique (h : Home t x u) (g : Home t x r) : u=r := by
  induction h generalizing r with
  | stop =>
    cases g with
    | stop => rfl
    | next k _ => exact False.elim (k rfl)
  | next h _ ih =>
    cases g with
    | stop => exact False.elim (h rfl)
    | next _ g => exact ih g

theorem Align.unique (h : Align B t u) (g : Align B t r) : u=r := by
  obtain ⟨_,_,_,_,a,c,e⟩ := h
  obtain ⟨_,_,_,_,a',c',e'⟩ := g
  obtain ⟨rfl,rfl⟩ := a.unique a'
  obtain ⟨rfl,rfl⟩ := c.unique c'
  exact e.unique e'

theorem Write.unique (h : Write B b t u) (g : Write B b t r) : u=r := by
  obtain ⟨_,_,_,_,_,_,a,c,e,h⟩ := h
  obtain ⟨_,_,_,_,_,_,a',c',e',g⟩ := g
  obtain ⟨rfl,rfl⟩ := a.unique a'
  obtain ⟨rfl,rfl⟩ := c.unique c'
  obtain ⟨rfl,rfl⟩ := e.unique e'
  exact h.unique g

theorem Until.arrive (v x : Int) (a : t≤u) (h : B u)
    (k : ∀ n, t≤n → n<u → ¬B n) :
    Until B v t x u (x+v*((u:Int)-t)) := by
  induction n : u-t generalizing t x with
  | zero =>
    rw [show t=u by omega]
    simpa using (Until.stop (v:=v) (x:=x) h)
  | succ n ih =>
    have p := ih (x+v) (t:=t+1) (by omega) (fun l e => k l (by omega)) (by omega)
    have m : (u:Int)-t=1+((u:Int)-↑(t+1)) := by omega
    rw [m,Int.mul_add,Int.mul_one,←Int.add_assoc]
    exact .next (k _ (Nat.le_refl _) (by omega)) p

theorem Leg.arrive (v x : Int) (a : t<u) (h : B u)
    (k : ∀ n, t<n → n<u → ¬B n) :
    Leg B v t x u (x+v*((u:Int)-t)) := by
  have m : (u:Int)-t=1+((u:Int)-↑(t+1)) := by omega
  rw [m,Int.mul_add,Int.mul_one,←Int.add_assoc]
  exact Until.arrive v (x+v) a h k

theorem Home.arrive (t n : Nat) : Home t (-16*(n:Int)) (t+n) := by
  induction n generalizing t with
  | zero => simpa using (Home.stop (t:=t))
  | succ n ih =>
    apply Home.next (by omega)
    rw [show -16*(↑(n+1):Int)+16= -16*(n:Int) by omega,
        show t+(n+1)=t+1+n by omega]
    exact ih _

/-- A speed is implemented by unit steps and then rest before the
next strobe. The finite choice of speeds is independent of the tape. -/
def travel (v : Int) (k : Nat) : Int :=
  if v<0 then -min (k:Int) (-v) else min (k:Int) v

theorem travel_unit (v : Int) (k : Nat) :
    -1≤travel v (k+1)-travel v k ∧ travel v (k+1)-travel v k≤1 := by
  simp only [travel]
  split <;> omega

theorem travel_span (v : Int) (P : Nat) (h : -16≤v) (k : v≤16) (r : 16≤P) :
    travel v 0=0 ∧ travel v P=v := by
  simp only [travel]
  split <;> omega

end Rule30.ForwardBounce
