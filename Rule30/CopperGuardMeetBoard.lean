import Rule30.CopperGuardMeetScan

/-!
One finite input patch per branch, with the same width, same
exteriors and same header 1101. Only the bit at the pin changes.
-/
namespace Rule30.Copper.GuardMeet
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Top Clock)
open Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)

def west : Int := 0-41*444
def floor : Int := west-41*9
def size := ((-395:Int)-floor).toNat
def select (w : Word) := (w.drop 1).headD false
def encoding : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start _ := floor+1
  data w := List.ofFn fun i : Fin size => start (select w) (floor+1+↑i.val)

variable (b : Bool)

theorem left : Lower (start b) west 4 := by
  have h : Lower (run base 444) 0 4 := by rw [restore];exact panel.1
  intro i
  rw [start,if_neg (by unfold west pin;omega)]
  exact rewound h i

theorem shifted : Lower (start b) floor 0 := (Coupler.downstream (left b) 9).phase (by decide)

theorem support (i : Int) (l : -395<i) : start b i=false := by
  rw [start,if_neg (by unfold pin;omega),limit i l]

private theorem zeroTail (n : Nat) : (⟨[false],by decide⟩ : Period).read n=false := by
  simp [Period.read]

theorem installed : encoding.row (input b)=start b := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  have g : select (input b)=b := by cases b <;> rfl
  simp only [g]
  by_cases h : i≤floor
  · rw [if_pos (by omega),wall_read]
    have z := shifted b (floor+1-i-1).toNat
    rw [show floor-↑(floor+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,g,
      show floor+1+↑(i-(floor+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,size] at a
  rw [support b i (by omega)]
  exact zeroTail _

theorem different (i : Int) :
    encoding.row (input true) i=(encoding.row (input false) i ^^ decide (i=pin)) := by
  rw [installed,installed,one]

private theorem odd (j : Nat) : 4*2^j%13≠0 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ,←Nat.mul_assoc];omega

def sender : Clock where
  x := start b
  d := -398
  P := 4
  E := Queue.Binary.age 0 (input b)
  B j := Copper.locate (start b) (-398) west (4*2^j)
  H := (crown b).returns (k:=15) (by cases b <;> decide +kernel)
  L j := Copper.found (left b) (by unfold west;decide) (odd j)

theorem loaded : Queue.Binary.Loaded (sender b) program := by
  have z : Top (start b) (-398) 11 := by
    have a := (crown b).higher 15
    rw [show upper b>>>15=11 by cases b <;> decide] at a
    exact a
  rw [Queue.Binary.Loaded,Queue.Binary.table,
    show Queue.Fast.raw program=[true,true,false,true] by decide]
  change (List.ofFn fun i : Fin 4 => start b (-398+↑i.val))=[true,true,false,true]
  have a : (List.ofFn fun i : Fin 4 => (11:Nat).testBit i.val)=[true,true,false,true] := by decide
  apply Eq.trans _ a
  apply congrArg List.ofFn
  funext i
  exact z i.val

theorem tap : (sender b).tap 4=pin :=
  (sender b).locate (crown b) 4 (by
    change Ray.walk (upper b) (4*2^4)=_
    cases b <;> decide +kernel)

theorem polarity : run (start b) 444 31=b := by
  have e := (crown b).run 444 0
  rw [Ruler.frame,show pin+↑(0:Nat)+↑(444:Nat)=31 from rfl] at e
  rw [e]
  cases b <;> decide +kernel

end Rule30.Copper.GuardMeet
