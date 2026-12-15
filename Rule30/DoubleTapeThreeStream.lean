import Rule30.DoubleTapeThreeSupply

/-!
Infinite control by one initial lower half-line. A three-cell patch
of the same upper carrier initializes all states, independently of
all commands. Ultimately periodic scripts give ultimately periodic
left input and the right exterior is blank.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open Ruler Routing.Op Receiver.Wave.Dispatch
set_option Elab.async false

abbrev Script := Nat → Key

def build (s : Script) (i : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => make (s i) (build s (i+1) n)

def tape (s : Script) (i : Nat) : Row := fun j => build s i ((-j).toNat/404+1) j

def state (s : Script) (q : State) : Nat → State
  | 0 => q
  | i+1 => next (s i) (state s q i)

def select (x : Row) (q : State) : Row := fun j =>
  if j= -2 then decide (q≠0) else
  if j=7 then decide (q≠1) else
  if j=9 then decide (q=1) else x j

def input (s : Script) (q : State) : Row := fun j =>
  if j< -2 then tape s 0 (j+2) else select (seed 2) q j

def Live (x : Row) (s : Script) (i : Nat) (q : State) :=
  Down x (tape s i) ∧ Mode x q

variable {x y : Row} {s : Script} {i j k m n : Nat} {p : Bool} {q : State}

theorem built (s : Script) (i : Nat) (a : k≤n) (b : k≤m) :
    Pins (build s i n) (404*k) (build s i m) := by
  induction k generalizing n m i with
  | zero => intro j lo hi;omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [build,build,Nat.mul_succ,Nat.add_comm (404*k) 404]
        exact make.pins _ (ih (i+1) (by omega : k≤n) (by omega : k≤m))

theorem tape.prefix (s : Script) (i n : Nat) : Pins (tape s i) (404*n) (build s i n) := by
  intro r lo hi
  by_cases le : n≤(-r).toNat/404+1
  · exact built s i le (Nat.le_refl _) r lo hi
  exact built s i (Nat.le_refl _) (Nat.le_of_not_ge le) r (by omega) hi

theorem tape.supply (s : Script) (i : Nat) :
    LeftEq (tape s i) (make (s i) (tape s (i+1))) := by
  intro j hi
  let n := (-j).toNat/404+1
  have lo : -↑(404*n:Nat)≤j := by unfold n;omega
  have e := tape.prefix s i (n+1) j (by omega) hi
  rw [build] at e
  exact e.trans (make.pins (s i) (tape.prefix s (i+1) n) j (by omega) hi).symm


theorem Mode.select (h : Mode x 2) (q : State) : Mode (Three.select x q) q := by
  have per (a : State) (j : Fin 22) : j.val<width a →
      (if -2+(j.val:Int)= -2 then decide (a≠0) else
        if -2+(j.val:Int)=7 then decide (a≠1) else
        if -2+(j.val:Int)=9 then decide (a=1) else (raw 2).testBit j.val)=
        (raw a).testBit j.val := by decide +revert +kernel
  have low : Fits (Three.select x q) (-2) (width q) (raw q) := by
    intro j hj
    have lt : j<22 := by unfold width at hj;omega
    rw [Three.select,h.now j lt]
    exact per q ⟨j,lt⟩ hj
  refine ⟨low,?_⟩
  have options := (show ∀ a : State, a=0 ∨ a=1 ∨ a=2 by decide) q
  rcases options with rfl|rfl|rfl
  · rw [show age 0=0 by rfl,Ruler.origin]
    exact low
  · have f : Fits (Three.select x 1) (-2) 22 1396055 := by
      intro j hj
      rw [Three.select,h.now j hj]
      have eq (j : Fin 22) :
          (if -2+(j.val:Int)= -2 then true else if -2+(j.val:Int)=7 then false else
            if -2+(j.val:Int)=9 then true else (raw 2).testBit j.val)=(1396055:Nat).testBit j.val :=
        by decide +revert +kernel
      exact eq ⟨j,hj⟩
    intro j hj

    have v : frame (Three.select x 1) 9 (-2+j)=(evolve 1396055 9).testBit j := by
      exact (Quick.reveal f 9) _ (Nat.lt_of_lt_of_le hj (by decide))
    rw [show age 1=9 by rfl]
    exact v.trans ((show LowEq (evolve 1396055 9) 8 4 by decide).read j hj)
  have eq : Three.select x 2=x := by
    funext j
    rw [Three.select]
    split
    · subst j;exact (h.now 0 (by decide)).symm
    split
    · subst j;exact (h.now 9 (by decide)).symm
    split
    · subst j;exact (h.now 11 (by decide)).symm
    rfl
  rw [eq]
  exact h.later

theorem input.live (s : Script) (q : State) : Live (input s q) s 0 q := by
  refine ⟨?_,((seed_ready 2).select q).copy (fun j hj => if_neg (by omega))⟩
  intro i hi
  rw [shift,input,if_pos (by omega),show i+ -2+2=i by omega]

theorem input.blank (s : Script) (q : State) (j : Int) (hi : 22≤j) : input s q j=false := by
  rw [input,if_neg (by omega),select,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact seed_blank _ _ hi

theorem input.finite (s : Script) (q r : State) (j : Int)
    (a : j≠ -2) (b : j≠7) (c : j≠9) : input s q j=input s r j := by
  simp [input,select,a,b,c]

theorem input.single (s : Script) (j : Int) :
    input s 0 j≠input s 2 j ↔ j= -2 := by
  by_cases e : j= -2
  · subst j;simp [input,select]
  simp [input,select,e]

theorem Live.lower (h : Live x s i q) : Down x (make (s i) (tape s (i+1))) :=
  LeftEq.trans h.1 (tape.supply s i)

theorem Live.read (h : Live x s i q) : read x=q := h.2.readout

theorem Live.write (h : Live x s i q) (a : s i=gate p) (v : Bool) :
    Live (run (poke x v) 404) s (i+1) (next (gate v) q) := by
  have l := h.lower
  rw [a] at l
  exact (l.poke v).send (h.2.poke v)

theorem Live.next (h : Live x s i q) : Live (run x 404) s (i+1) (Three.next (s i) q) :=
  h.lower.send h.2

theorem Live.advance (h : Live x s 0 q) (i : Nat) :
    Live (run x (404*i)) s i (state s q i) := by
  induction i with
  | zero => rw [Nat.mul_zero,run,state];exact h
  | succ i ih => rw [Nat.mul_succ,run_add,state];exact ih.next

theorem input.read (s : Script) (q : State) (i : Nat) :
    read (run (input s q) (404*i))=state s q i := ((input.live s q).advance i).read

theorem tape.repeat (a b : Nat) (e : ∀ j, s (a+j)=s (b+j)) : tape s a=tape s b := by
  have same (n : Nat) (a b : Nat) (e : ∀ j, s (a+j)=s (b+j)) :
      build s a n=build s b n := by
    induction n generalizing a b with
    | zero => rfl
    | succ n ih =>
      rw [build,build,show s a=s b from e 0,ih _ (b+1) (fun j => by
        rw [Nat.add_assoc,Nat.add_assoc];exact e (1+j))]
  funext j
  exact congrFun (same _ _ _ e) j

theorem Live.periodic (h : Live x s 0 q) (a d : Nat) (pos : 0<d)
    (e : ∀ j, s (a+d+j)=s (a+j)) : Pulse.eventuallyRepeats x := by
  apply Pulse.half_period (404*(a+d)) (404*a) (404*d) (-2-↑(404*(a+d):Nat)) (by omega)
  intro j lo
  let i := j+↑(404*(a+d):Nat)+2
  have neg : i<0 := by unfold i;omega
  have u := (h.advance (a+d)).1 i neg
  have v := (h.advance a).1 i neg
  rw [tape.repeat _ _ e,shift] at u
  rw [shift] at v
  rw [frame,frame,show j+↑(404*(a+d):Nat)=i+ -2 by unfold i;omega,
    show j+↑(404*d:Nat)+↑(404*a:Nat)=i+ -2 by unfold i;omega]
  exact u.trans v.symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
