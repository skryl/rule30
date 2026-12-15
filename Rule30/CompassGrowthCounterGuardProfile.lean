import Rule30.CompassGrowthCounterGuardInput

/-!
The entire unedited detector history through a guarded deadline
depends only on the guard depth D, after omitting leading blanks.
Compute it backwards over a triangle of D+1 bits. A finite check
can then certify that a shorter fixed word has no earlier hits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
open Ruler (frame)

def line (x : Row) (j : Int) : Nat → List Bool
  | 0 => []
  | n+1 => x j::line x (j-1) n

def back (a b : Bool) : List Bool → List Bool
  | [] => []
  | v::vs => let q := v ^^ (a || b)
             q::back q a vs

theorem inverse (x : Row) (j : Int) (n : Nat) :
    back (x (j+1)) (x (j+2)) (line (frame x 1) j n)=line x j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have a := Pulse.update x 0 j
    rw [Ruler.origin] at a
    have g := ih (j-1)
    rw [show j-1+1=j by omega,show j-1+2=j+1 by omega] at g
    rw [line,line,back,a]
    simp only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false,g]

theorem lookup (x : Row) (j : Int) {r n : Nat} (a : r<n) :
    ((line x j n)[r]?).getD false=x (j-↑r) := by
  induction n generalizing j r with
  | zero => omega
  | succ n ih =>
    cases r with
    | zero => simp [line]
    | succ r =>
      rw [line,List.getElem?_cons_succ,ih _ (by omega),show j-1-↑r=j-↑(r+1:Nat) by omega]

def profile (D : Nat) : Nat → List Bool
  | 0 => List.replicate (D+1) true
  | u+1 => back false false (profile D u)

def read (xs : List Bool) (d i : Nat) :=
  if i≤d then (xs[d-i]?).getD false else false

def hit (w d : Nat) (xs : List Bool) :=
  decide (read xs d 0=false ∧ ∀ j : Fin w, read xs d (j.val+1)=true)

def passed (w D : Nat) := (List.range D).all fun u =>
  !(hit w (D-(u+1)) (profile D (u+1)))

theorem line_of {x : Row} {D : Nat} (a : ∀ i : Int, -↑D≤i → i≤0 → x i=true) :
    line x 0 (D+1)=List.replicate (D+1) true := by
  suffices ∀ n : Nat, ∀ j : Int, j≤0 → -↑D<j-↑n+2 →
      line x j n=List.replicate n true from this _ _ (by omega) (by omega)
  intro n
  induction n with
  | zero => intros;rfl
  | succ n ih =>
    intro j l f
    rw [line,a _ (by omega) l,ih _ (by omega) (by omega),List.replicate_succ]

variable {k : Nat} (p : Program k) (c : State k) (n : Nat)

theorem traced {u : Nat} (a : u≤extent p c n) :
    line (Fast.origin (start p c+(deadline p c n-u))) 0 (extent p c n+1)=
      profile (extent p c n) u := by
  have z := far p c n
  induction u with
  | zero =>
    rw [profile,Nat.sub_zero,z.2.2.2]
    apply line_of
    intro i l f
    have y : extent p c n<depth (height p c n) := order (by unfold height;omega)
    exact white _ (by omega) f
  | succ u ih =>
    let t := start p c+(deadline p c n-(u+1))
    have y := inverse (Fast.origin t) 0 (extent p c n+1)
    have b : Clock.Top (Fast.origin t) := Clock.one.after _
    rw [b.2 _ (by decide),b.2 _ (by decide),Fast.origin,←Ruler.add,
      show t+1=start p c+(deadline p c n-u) by unfold t;omega] at y
    rw [profile,←ih (by omega)]
    exact y.symm

theorem value {u : Nat} (a : u≤extent p c n) (j : Nat) :
    let r := deadline p c n-u
    run (plain p c n) r j=read (profile (extent p c n) u) (extent p c n-u) j := by
  have z := far p c n
  dsimp only
  rw [plain,moving,read]
  split
  · rename_i l
    rw [←traced p c n a,lookup _ _ (by omega)]
    congr 1
    omega
  exact (Clock.one.after _).2 _ (by omega)

theorem captured (w : Nat) {u : Nat} (a : u≤extent p c n) :
    (detector w).fires (run (plain p c n) (deadline p c n-u)) ↔
      hit w (extent p c n-u) (profile (extent p c n) u)=true := by
  rw [fires,hit,decide_eq_true_iff,←show (↑(0:Nat):Int)=0 by rfl]
  simp only [value p c n a]
  constructor
  · rintro ⟨h,f⟩
    exact ⟨h,fun j => f _ (by omega) (by omega)⟩
  rintro ⟨h,f⟩
  refine ⟨h,?_⟩
  intro j l g
  simpa only [Nat.sub_add_cancel l] using f ⟨j-1,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
