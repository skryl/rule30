import Rule30.LampStopOctaveHalfCheck
import Rule30.HiddenFollowPhaseBridge

/-!
Division with remainder on a phase-34 pulse. Every nonnegative k
uses the same 164 initial cells. At the first departure of their
western edge, the delay is exactly 68 floor(k/2) plus a constant.
The 14 raw cells then present there have just one variable site.
-/
namespace Rule30.LampStop.Octave.Half
open HiddenFollow.Phase
open HiddenTile (Strip tick)
open Ruler (frame)
open Bridge (Arrival)

def place (j : Int) (y : Row) : Row := fun i =>
  if i<j-164 then y i else plate.testBit (i-(j-164)).toNat
def time (k : Nat) := 146+68*(k/2)
def parity (k : Nat) := decide (k%2=1)
def Border68 := Band.Pair clock
def Front (x : Row) (j : Int) (t : Nat) (d : Bool) :=
  Band.Flight clock x j t 14 (code d)

variable {x y : Row} {j : Int} {k t : Nat} {d : Bool}

theorem stable (i : Nat) :
    layer i<2^164 ∧ eff (layer i)=clock i ∧
    ∀q : Fin 4,eff q.val=drive i →
      tick (2^164*q.val+layer i)%2^164=layer (i+1) := by
  have z := checked ⟨i%68,by omega⟩
  dsimp only [layer,clock,drive,pair] at z ⊢
  rw [Nat.mod_mod,show (30+i%68)%34=(30+i)%34 by omega,
    show (i%68+1)%68=(i+1)%68 by omega] at z
  exact z

theorem west (j : Int) (y : Row) (i : Int) (l : i<j-164) : place j y i=y i := by
  rw [place,if_pos l]

theorem present (h : ∀i,i<j → x i=place j y i) : Strip x (j-164) 164 plate := by
  intro i l
  rw [h _ (by omega),place,if_neg (by omega),show (j-164+↑i-(j-164)).toNat=i by omega]

theorem transfer (w : Strip x (j-164) 164 plate) (a : Arrival x j 30 .high (34*k)) :
    Front x (j-164) (time k) (parity k) := by
  have f : Band.Idle drive x j (34*k) := a.1
  obtain ⟨b,g⟩ := Band.idle (by decide) stable w f
  have z := HiddenTile.Pace.join b a.2.1 (stable (34*k)).1
  by_cases e : k%2=1
  · have eq : layer (34*k)=layer 34 := by
      unfold layer
      rw [show 34*k%68=34%68 by omega]
    rw [eq] at z
    rw [parity,decide_eq_true e,show time k=34*k+112 by unfold time;omega]
    exact Band.flight g z check_odd (fun i => by
      rw [clock,clock,show (34+i)%68=(34*k+i)%68 by omega])
  have eq : layer (34*k)=layer 0 := by
    unfold layer
    rw [show 34*k%68=0%68 by omega]
  rw [eq] at z
  rw [parity,decide_eq_false e,show time k=34*k+146 by unfold time;omega]
  exact Band.flight g z check_even (fun i => by
    rw [clock,clock,show (0+i)%68=(34*k+i)%68 by omega])

theorem issue (h : ∀i,i<j → x i=place j y i) (a : Arrival x j 30 .high (34*k)) :
    Front x (j-164) (time k) (parity k) :=
  transfer (present h) a

theorem raw (h : Front x j t d) : run x t (j+8+↑t)=d := by
  have g := h.2 8 (by decide)
  rw [frame,show ↑(8:Nat)=(8:Int) by decide] at g
  exact g.trans (by cases d <;> decide)

theorem departed (h : Front x j (time k) d) :
    ¬Border68 (frame x (time k)) j (time k) := by
  intro e
  obtain ⟨q,u,f⟩ := Band.Pair.small e
  have m : eff q.val=eff (code d) := by
    have v : q.val%4=code d%4 := by
      change q.val%2^2=code d%2^2
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
      by_cases l : i<2
      · rw [←u _ l,←h.2 _ (by omega)]
      simp [l]
    rw [eff,eff,v,show q.val%2=code d%2 by omega]
  rw [m,clock,show time k%68=146%68 by unfold time;omega] at f
  cases d
  · exact words.2.2.1 f
  exact words.2.2.2 f

end Rule30.LampStop.Octave.Half
