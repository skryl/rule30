import Rule30.DoubleTapeStationSupply

/-! An arbitrary sequence of NAND collisions at one station.
A constant stream of high commands makes the first branch a
persistent alternating marker. The lower tape is shared by both
possible initial bits, and is ultimately periodic for this stream. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station
open Ruler Routing.Op
set_option Elab.async false

abbrev Script := Nat → Bool

def build (s : Script) (i : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => make (s i) (build s (i+1) n)

def tape (s : Script) (i : Nat) : Row := fun j => build s i ((-j).toNat/303+1) j

def state (s : Script) (q : Bool) : Nat → Bool
  | 0 => q
  | i+1 => result (s i) (state s q i)

def seed (s : Script) (q : Bool) (tail : Row) : Row := fun j =>
  if j< -5 then tape s 0 (j+5) else
    if j= -2 then q else
      if j<10 then (marker true).testBit (j+5).toNat else tail j

def Live (x : Row) (s : Script) (i : Nat) (q : Bool) :=
  Down x (tape s i) ∧ ∃ a, Signal x a q

variable {x y : Row} {s : Script} {i j k m n : Nat} {p q : Bool}

theorem built (s : Script) (i : Nat) (a : k≤n) (b : k≤m) :
    Pins (build s i n) (303*k) (build s i m) := by
  induction k generalizing n m i with
  | zero => intro j lo hi;omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [build,build,Nat.mul_succ,Nat.add_comm (303*k) 303]
        exact make.pins _ (ih (i+1) (by omega : k≤n) (by omega : k≤m))

theorem tape.prefix (s : Script) (i n : Nat) : Pins (tape s i) (303*n) (build s i n) := by
  intro r lo hi
  by_cases le : n≤(-r).toNat/303+1
  · exact built s i le (Nat.le_refl _) r lo hi
  exact built s i (Nat.le_refl _) (Nat.le_of_not_ge le) r (by omega) hi

theorem tape.supply (s : Script) (i : Nat) :
    LeftEq (tape s i) (make (s i) (tape s (i+1))) := by
  intro j hi
  let n := (-j).toNat/303+1
  have lo : -↑(303*n:Nat)≤j := by unfold n;omega
  have e := tape.prefix s i (n+1) j (by omega) hi
  rw [build] at e
  exact e.trans (make.pins (s i) (tape.prefix s (i+1) n) j (by omega) hi).symm

theorem seed.mode (s : Script) (q : Bool) (tail : Row) : Mode (seed s q tail) q := by
  intro i hi
  have bound : width false q≤15 := by cases q <;> decide
  rw [seed,if_neg (by omega)]
  have f (q : Bool) (i : Fin 15) : i.val<width false q →
      (if -5+(i.val:Int)= -2 then q else (marker true).testBit i.val)=
      (payload false q).testBit i.val := by decide +revert +kernel
  rw [if_pos (show -5+↑i<(10:Int) by omega),show (-5+↑i+5:Int).toNat=i by omega]
  exact f q ⟨i,by omega⟩ hi

theorem seed.live (s : Script) (q : Bool) (tail : Row) : Live (seed s q tail) s 0 q := by
  refine ⟨?_,false,seed.mode _ _ _⟩
  intro i hi
  rw [shift,seed,if_pos (by omega),show i+ -5+5=i by omega]

theorem seed.single (s : Script) (tail : Row) (j : Int) :
    seed s true tail j≠seed s false tail j ↔ j= -2 := by
  by_cases e : j= -2
  · subst j;simp [seed]
  simp [seed,e]

theorem Live.lower (h : Live x s i q) : Down x (make (s i) (tape s (i+1))) :=
  LeftEq.trans h.1 (tape.supply s i)

theorem Live.drive (h : Live x s i q) : Drive x (s i) := h.lower.drive

theorem Live.read (h : Live x s i q) :
    x (-22)=s i ∧ x (-21)=true ∧ x (-2)=q ∧ x (-1)=true := by
  obtain ⟨a,b⟩ := h.2
  exact ⟨h.drive.read.1,h.drive.read.2,b.read⟩

theorem Live.write (h : Live x s i q) (p : Bool) :
    Live (run (poke x p) 303) s (i+1) (result p q) := by
  obtain ⟨_,g⟩ := h.2
  have r := (h.lower.poke p).send (g.poke p)
  exact ⟨r.1,false,r.2.1⟩

theorem Live.next (h : Live x s i q) : Live (run x 303) s (i+1) (result (s i) q) := by
  obtain ⟨_,g⟩ := h.2
  have r := h.lower.send g
  exact ⟨r.1,false,r.2.1⟩

theorem Live.advance (h : Live x s 0 q) (i : Nat) :
    Live (run x (303*i)) s i (state s q i) := by
  induction i with
  | zero => rw [Nat.mul_zero,run,state];exact h
  | succ i ih => rw [Nat.mul_succ,run_add,state];exact ih.next

theorem Live.physical (h : Live x s 0 q) (i : Nat) :
    let y := run x (303*i)
    y (-22)=s i ∧ y (-2)=state s q i ∧
    run x (303*(i+1)) (-2)=(!(y (-22) && y (-2))) := by
  have g := h.advance i
  have r := (h.advance (i+1)).read.2.2.1
  dsimp only
  rw [g.read.1,g.read.2.2.1,r,state]
  exact ⟨rfl,rfl,rfl⟩

def high : Script := fun _ => true

theorem state.high (q : Bool) (n : Nat) :
    state Station.high q (2*n)=q ∧ state Station.high q (2*n+1)=(!q) := by
  induction n with
  | zero => simp [state,result,Station.high]
  | succ n ih =>
    have first : state Station.high q (2*(n+1))=q := by
      rw [show 2*(n+1)=2*n+1+1 by omega,state,ih.2]
      simp [result,Station.high]
    refine ⟨first,?_⟩
    rw [state,first]
    simp [result,Station.high]

theorem Live.repeat (h : Live x high 0 q) (n : Nat) :
    run x (606*n) (-2)=q ∧ run x (606*n+303) (-2)=(!q) := by
  rw [show 606*n=303*(2*n) by omega,show 303*(2*n)+303=303*(2*n+1) by omega,
    (h.advance _).read.2.2.1,(h.advance _).read.2.2.1]
  exact state.high _ _

theorem tape.constant (i : Nat) : tape high i=tape high 0 := by
  have e (k : Nat) (i : Nat) : build high i k=build high 0 k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [build,build,ih (i+1),ih (0+1)];rfl
  funext j
  exact congrFun (e _ i) j

theorem Live.periodic (h : Live x high 0 q) : Pulse.eventuallyRepeats x := by
  apply Pulse.half_period 303 0 303 (-308) (by decide)
  intro j lo
  have a := h.next.1 (j+308) (by omega)
  have b := h.1 (j+308) (by omega)
  rw [tape.constant,shift,show j+308+ -5=j+303 by omega] at a
  rw [shift,show j+308+ -5=j+↑(303:Nat) by omega] at b
  rw [Ruler.origin,frame]
  exact a.trans b.symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station
