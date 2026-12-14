import Rule30.CompassSwitchProgram
import Rule30.CompassDuplexRail

/-!
A five-site reference pattern and a blank right exterior. The
first thirteen sites of the pattern return every 32 ticks.
The tape is measured by differences from the reference farther left.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe
open Ruler
open Arithmetic (Tape Transform Agree Unitriangular iterate)
open Odometer (blank)

def rail : Row := fun j => decide (j%5<3)
def seed : Row := fun j => if j<0 then rail j else false
def loc (d : Nat) : Int := -14-↑d
def put (u : Tape) : Row := fun j =>
  if j≤ -14 then rail j ^^ u (-14-j).toNat else seed j
def mask (x : Row) : Tape := fun d => x (loc d) ^^ rail (loc d)
def Ready (x : Row) := ∀ j≥ -13, x j=seed j

theorem rail.shift (j : Int) (k : Nat) : rail (j+↑(5*k:Nat))=rail j := by
  rw [rail,rail,show (j+↑(5*k:Nat))%5=j%5 by omega]

theorem rail.tick (j : Int) : (rail j ^^ (rail (j+1) || rail (j+2)))=rail (j+3) := by
  have h (a : Int) : rail (j+a)=rail (j%5+a) := by
    rw [rail,rail,show (j+a)%5=(j%5+a)%5 by omega]
  rw [h 1,h 2,h 3,show rail j=rail (j%5) by simp [rail]]
  rcases (show j%5=0 ∨ j%5=1 ∨ j%5=2 ∨ j%5=3 ∨ j%5=4 by omega) with e|e|e|e|e <;>
    rw [e] <;> decide

theorem rail.after (t : Nat) (j : Int) : frame rail t j=rail (j+3*t) := by
  induction t generalizing j with
  | zero => rw [origin];simp
  | succ n ih =>
    rw [add,Rotor.tick,ih,ih,ih,show j+1+3*n=j+3*n+1 by omega,
      show j+2+3*n=j+3*n+2 by omega,rail.tick,
      show j+3*↑n+3=j+3*↑(n+1:Nat) by omega]

theorem rail.period (k : Nat) : frame rail (5*k)=rail := by
  funext j
  rw [after,show (3:Int)*↑(5*k:Nat)=↑(5*(3*k):Nat) by omega,shift]

theorem cone {x y : Row} {a : Int} {t : Nat} (h : ∀ j, a≤j → j≤a+2*t → x j=y j) :
    frame x t a=frame y t a :=
  light_cone fun j lo hi => h _ (by omega) (by omega)

theorem seed.below (j : Int) (h : j<0) : seed j=rail j := by simp [seed,h]

theorem seed.clear (t : Nat) {j : Int} (h : j+2*t<0) :
    frame seed t j=rail (j+3*t) := by
  rw [← rail.after]
  exact cone (fun k _ hi => seed.below _ (by omega))

theorem seed.header : Switch.Strip seed (-13) 0x739 := by
  intro i
  by_cases h : i<13
  · exact (show ∀ j : Fin 13, seed (-13+j.val)=(0x739:Nat).testBit j.val
      by decide +kernel) ⟨i,h⟩
  rw [seed,if_neg (by omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0x739<2^13 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem put.ready (u : Tape) : Ready (put u) := by
  intro j h
  rw [put,if_neg (by omega)]

theorem Ready.reset {x : Row} (h : Ready x) : Ready (frame x 32) := by
  have q := seed.header.after 32
  rw [show Four.sweep 1 0x739 32=0x739 by decide +kernel] at q
  intro j hj
  rw [same h 32 j hj]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j= -13+↑i := ⟨(j+13).toNat,by omega⟩
  exact (q i).trans (seed.header i).symm

theorem put.at (u : Tape) (d : Nat) : put u (loc d)=(rail (loc d) ^^ u d) := by
  rw [put,if_pos (by unfold loc;omega),
    show ((-14:Int)-loc d).toNat=d by unfold loc;omega]

theorem put.blank : put Odometer.blank=seed := by
  funext j
  rw [put]
  split
  · rw [seed.below _ (by omega)];simp [Odometer.blank]
  rfl

theorem mask.put (u : Tape) : mask (Probe.put u)=u := by
  funext d
  rw [mask,Probe.put.at]
  exact (show ∀ a b : Bool, ((a ^^ b) ^^ a)=b by decide) _ _

theorem Ready.whole {x : Row} (h : Ready x) : put (mask x)=x := by
  funext j
  by_cases hi : -13≤j
  · exact (put.ready _ j hi).trans (h _ hi).symm
  obtain ⟨d,rfl⟩ : ∃ d, j=loc d := ⟨(-14-j).toNat,by unfold loc;omega⟩
  rw [put.at,mask]
  exact (show ∀ a b : Bool, (a ^^ (b ^^ a))=b by decide) _ _

def view (t : Nat) : Transform := fun u => mask (frame (put u) t)
def step := view 32

theorem put.agree {u v : Tape} {d : Nat} (h : Agree d u v) :
    ∀ j>loc d, put u j=put v j := by
  intro j hj
  rw [put,put]
  split
  · rw [h _ (by unfold loc at hj;omega)]
  rfl

theorem view.law (t : Nat) : Unitriangular (view t) := by
  intro u v d h
  have g := put.agree h
  by_cases e : u d=v d
  · have a : ∀ j≥loc d, put u j=put v j := by
      intro j hj
      by_cases b : j=loc d
      · rw [b,put.at,put.at,e]
      exact g j (by omega)
    simp [view,mask,same a t _ (Int.le_refl _),e]
  have p : Rightmost (put u) (put v) (loc d) := by
    refine ⟨?_,g⟩
    rw [put.at,put.at]
    simpa using e
  exact (show ∀ a b c d f : Bool, a≠b → c≠d →
    ((a ^^ f) ^^ (b ^^ f))=(c ^^ d) by decide) _ _ _ _ _ (front p t).1 e

theorem advance (u : Tape) : frame (put u) 32=put (step u) :=
  (put.ready u).reset.whole.symm

theorem orbit (u : Tape) (n : Nat) : frame (put u) (32*n)=put (iterate step n u) := by
  induction n with
  | zero => rw [Nat.mul_zero,origin];rfl
  | succ n ih => rw [Nat.mul_succ,add,ih,advance];rfl

end Rule30.Rotor.Front.Pair.Compass.Probe
