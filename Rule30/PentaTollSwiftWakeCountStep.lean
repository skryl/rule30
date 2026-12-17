import Rule30.PentaTollSwiftWakeCount

/-!
The next upper digit is the actual emitted bit. The NOR one cell
east produces the zero flag. These conclusions also hold after
a single change to the upper digit, starting with the next turn.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder.Count
open Carrier
set_option Elab.async false
set_option maxHeartbeats 1800000

def test (s : Nat) (f : Bool) : Check := ⟨s,s,f,false⟩

theorem changed (b c f : Bool) (s : Nat) (l : 610<s) {t : Nat} (e : s≤t) :
    path b c (test s f) t 114=(ray (input b c) t 114 ^^ f) := by
  have g := (latch b c (test s f) l l (Nat.le_trans (Nat.le_of_lt l) e)).1
  simpa [test,Check.phase,e] using g

theorem shaped (b c f : Bool) (m s : Nat) (p : 610<s) (g : s<beat m) :
    Shape (path b c (test s f)) (beat m) := by
  have q := compact b c m (by unfold beat at g;omega)
  obtain ⟨a,h,v,u,d,z⟩ := q
  dsimp only [Shape]
  rw [west b c _ _ 112 (by decide),west b c _ _ 91 (by decide),
    west b c _ (beat m+5) 91 (by decide),changed _ _ _ _ p (by omega),
    changed _ _ _ _ p (by omega),changed _ _ _ _ p (by omega),
    changed _ _ _ _ p (by omega),changed _ _ _ _ p (by omega),a,h,v,u,d,z]
  exact (show ∀ a b f : Bool,a=a ∧ ((!b) ^^ f)=(!(b ^^ f)) ∧
    ((a ^^ b) ^^ f)=(a ^^ (b ^^ f)) ∧ ((a ^^ b) ^^ f)=(a ^^ (b ^^ f)) ∧
    (!a)=(!a) ∧ ((!(a ^^ b)) ^^ f)=(!(a ^^ (b ^^ f))) by decide) _ _ _

theorem numerical (a h : Bool) :
    value (!a) (!(a ^^ h))=(value a h+3)%4 ∧
      ((a && !h)=true ↔ value (!a) (!(a ^^ h))=0) := by
  cases a <;> cases h <;> decide

theorem advance (b c : Bool) (q : Check) (t : Nat)
    (l : 610≤t) (p : 610<q.early) (v : 610<q.late)
    (r : Shape (path b c q) t) (h : path b c q t 116=path b c q t 114) :
    Step (path b c q) t := by
  let x := path b c q
  let a := x t 91
  let y := x t 114
  obtain ⟨k,_,u,w,d,e⟩ := r
  have step (s : Nat) (r : 610≤s) : x (s+1) 116=(!x s 114) ∧
      x (s+1) 117=(!(x s 116 || x s 117)) := copy b c q p v r
  have ca : x (t+2) 116=(!(a ^^ y)) := by rw [(step _ (by omega)).1,show x (t+1) 114=(a ^^ y) from u]
  have cb : x (t+3) 116=(!(a ^^ y)) := by rw [(step _ (by omega)).1,show x (t+2) 114=(a ^^ y) from w]
  have m : x (t+2) 117=y := by
    rw [(step (t+1) (by omega)).2,(step t l).1,(step t l).2,show x t 116=x t 114 from h]
    exact (show ∀ a b : Bool,(!(!a || !(a || b)))=a by decide) _ _
  have result : x (t+3) 117=(a && !y) := by
    rw [(step (t+2) (by omega)).2,ca,m]
    exact (show ∀ a b : Bool,(!(!(a ^^ b) || b))=(a && !b) by decide) _ _
  refine ⟨k,(west _ _ _ _ 113 (by decide)).trans (walls _ _ l).1,u,
    (latch b c q p v (by omega : 610≤t+2)).2,ca,m,cb,result,d,e.trans cb.symm,?_⟩
  change value (x (t+5) 91) (x (t+5) 114)=(value a y+3)%4 ∧
    (x (t+3) 117=true ↔ value (x (t+5) 91) (x (t+5) 114)=0)
  rw [result,show x (t+5) 91=(!a) from d,show x (t+5) 114=(!(a ^^ y)) from e]
  exact numerical _ _

theorem turn (b c f : Bool) (m s : Nat) (l : 610<s) (p : s<beat m) :
    Step (path b c (test s f)) (beat m) := by
  have h := shaped b c f m s l p
  apply advance b c (test s f) (beat m) (by omega) l l h
  have z := (copy b c (test s f) l l (by omega : 610≤beat m-1)).1
  rw [show beat m-1+1=beat m by omega,h.2.1,Bool.not_not] at z
  exact z

theorem ordinary (b c : Bool) (m : Nat) : Step (ray (input b c)) (beat m) := by
  have eq : path b c (test 611 false)=ray (input b c) := funext (plain _ _ _ rfl rfl)
  rw [←eq]
  by_cases e : m=0
  · subst m
    have w : ∀ b c : Bool,atRay b c 610 116=atRay b c 610 114 := by decide +kernel
    apply advance b c (test 611 false) 610 (by decide) (by decide) (by decide)
    · rw [eq];exact firstShape b c
    rw [eq,←accurate _ _ _ _ (by decide) (by decide),←accurate _ _ _ _ (by decide) (by decide)]
    exact w b c
  exact turn _ _ _ _ _ (by decide) (by unfold beat;omega)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder.Count
