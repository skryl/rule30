import Rule30.CompassGrowthCounterRaceEdit

/-!
The physical comparison can advance by any fixed positive number
of pairs at a time, and can be entered at any pair boundary with
those scaled amounts. This will let another controller feed it a
remainder and a fresh register.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Scale
open Stop (detector)
open Beacon (Task large)

inductive Rel (s : Nat) : State → Row → Prop where
  | first (a b i x y : Nat) (l : a=i+s*x) (u : b=i+s*y) :
      Rel s (initial x y) (run (seed a b) (286*i))
  | second (a b i x y : Nat) (l : a=i+s*x) (u : b=i+s*(y+1)) :
      Rel s (other x y) (run (seed a b) (286*i+26))
  | add (a b y : Nat) (u : b=a+s*(y+1)) :
      Rel s (refund y) (run (seed a b) (change a))
  | growth (c : Task) (z : Row) (h : Beacon.VisitAt 0 c z) : Rel s (late c) z
  | terminal (x : Nat) (z : Row) (e : detector.fires z) : Rel s (done x) z

variable {s a b i x y : Nat}

theorem chosenY (p : 0<s) (l : a=i+s*x) (u : b=i+s*y) :
    outputY (probeY a b i)=decide (y=0) ∧
    answerY x y (outputY (probeY a b i))=Two.step program (initial x y) := by
  rw [(yGate (by omega : i≤a) (by omega : i≤b)).1]
  cases y with
  | zero => simp [u,answerY,Two.step,initial,program,done]
  | succ y =>
    rw [Nat.mul_succ] at u
    simp [show i≠b by omega,answerY,Two.step,initial,program,other]

theorem chosenX (p : 0<s) (l : a=i+s*x) (u : b=i+s*(y+1)) :
    outputX (probeX a b i)=decide (x≠0) ∧
    answerX x y (outputX (probeX a b i))=Two.step program (other x y) := by
  rw [Nat.mul_succ] at u
  rw [(xGate (by omega : i≤a) (by omega : i<b)).1]
  cases x with
  | zero => simp [l,answerX,Two.step,other,program,refund]
  | succ x =>
    rw [Nat.mul_succ] at l
    simp [show i≠a by omega,answerX,Two.step,other,program,initial]

def simulation (p : 0<s) : Two.Realizes program detector where
  Rel := Rel s
  finish := by
    intro c z h f
    cases h with
    | terminal x z e => exact ⟨0,e⟩
    | growth t _ _ => exact False.elim (live t f)
    | _ => cases f
  advance := by
    intro c z h f
    cases h with
    | terminal _ _ _ => exact False.elim (f rfl)
    | growth c z v =>
      rw [late_step]
      exact ⟨Beacon.lag 0 c,Beacon.progress 0 c,.growth _ _ v.next,fun t _ q => v.quiet ⟨t,q⟩⟩
    | add a b y u =>
      rw [Nat.mul_succ] at u
      have e : a<b := by omega
      have h : Two.step program (refund y)=late (large (y+1)) := rfl
      rw [h]
      refine ⟨9,by decide,?_,fun t _ g => (armed e).quiet ⟨t,g⟩⟩
      rw [←run_add]
      exact .growth _ _ ⟨_,9,armed e,rfl,run_add _ _ _⟩
    | first a b i x y l u =>
      obtain ⟨g,r⟩ := chosenY p l u
      rw [←r,g]
      refine ⟨26,by decide,?_,?_⟩
      · rw [←run_add]
        cases y with
        | zero =>
          have e : i=b := by simpa using u.symm
          subst i
          exact .terminal _ _ (wins (by omega : b≤a)).1
        | succ y => exact .second _ _ _ x y l u
      intro t ht
      rw [←run_add]
      exact safe (by unfold due;omega)
    | second a b i x y l u =>
      obtain ⟨g,r⟩ := chosenX p l u
      rw [←r,g]
      have b' := u
      rw [Nat.mul_succ] at b'
      cases x with
      | zero =>
        have e : i=a := by simpa using l.symm
        subst i
        refine ⟨29,by decide,?_,?_⟩
        · rw [←run_add];exact .add _ _ _ u
        intro t ht
        rw [←run_add]
        exact safe (by unfold due;omega)
      | succ x =>
        rw [Nat.mul_succ] at l
        refine ⟨286*s-26,by omega,?_,?_⟩
        · rw [←run_add,show 286*i+26+(286*s-26)=286*(i+s) by omega]
          exact .first _ _ _ x y (by omega) (by omega)
        intro t ht
        rw [←run_add]
        exact safe (by unfold due;omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Scale
