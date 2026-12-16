import Rule30.CopperFuseCarrier

/-! At the common physical contact the head tap is site 31. Site 29
carries the complement of the next generated symbol. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
open Loop (Setup)
open Flag (rank span header roof pin west entry lag pos offset medium)
open Queue.Tower.Sentry.Canal
open Flag (detector tested Match captured)
open Queue.Binary (parse Move)
open Flag (Reads Contains shape decoded)
set_option maxRecDepth 4096
def unit (q : Setup) (a b : Bool) : Clock where
  x := start q a b
  d := header q
  P := 128
  E := 0
  B j := Copper.locate (start q a b) (header q) (west q) (128*2^j)
  H := Flag.topReturn (literal q a b)
  L j := Copper.found (left q a b) (Flag.westOf q) (Flag.dyad j)

theorem unitTap (q : Setup) (a b : Bool) : (unit q a b).tap (rank q.k)=pin q :=
  ((unit q a b).change (rank q.k)).unique (rayed q a b)

theorem loaded (q : Setup) (a b : Bool) : Queue.Binary.Loaded (unit q a b) program := by
  rw [Queue.Binary.Loaded,Queue.Binary.table,show (Queue.Fast.raw program).length=18 by decide]
  have r : (List.ofFn fun i : Fin 18 => Flag.raw.testBit i.val)=Queue.Fast.raw program := by decide
  apply Eq.trans _ r
  apply congrArg List.ofFn
  funext i
  exact literal q a b i.val

variable (n : Nat) (a b : Bool)

def sender := delayed (unit (setup n) a b) (oddScale n b) (age 0 (input n a b))

theorem literalTable : Queue.Binary.Loaded (sender n a b) program :=
  keepProgram _ _ _ (loaded _ _ _)

theorem address : (sender n a b).tap (count n+1)+↑(travel n b)=31 := by
  have h : (sender n a b).tap (count n+1)=pin (setup n)+128 := by
    rw [sender,carried,show count n+1=rank (setup n).k from rfl,unitTap];rfl
  rw [h,Flag.pin,←sync n b];omega

private theorem actual (c : Clock) {p : Nat} (g : p%2=1) (e t : Nat) (i : Int) :
    (delayed c g e).row t i=run c.x (c.P+c.P*p*t) (i+↑(c.P*p*t)) := by
  rw [run_add];rfl

theorem readAt (i : Int) :
    (sender n a b).row (epoch n b) i=
      run (start (setup n) a b) (span (setup n)) (i+↑(travel n b)) := by
  rw [sender,actual,←sync n b]
  rfl

theorem tapValue :
    let c := sender n a b
    let d := c.tap (count n+1)
    d+↑(travel n b)=31 ∧ c.row (epoch n b) d=a ∧ c.row (epoch n b) (d-2)=(!b) := by
  dsimp only
  have h := address n a b
  refine ⟨h,?_⟩
  rw [readAt,readAt,h,show (sender n a b).tap (count n+1)-2+↑(travel n b)=29 by omega]
  exact received _ _ _ (thick n)

theorem erased (v : Bool) (k : Nat) (w : Word) :
    let x := retarget (run (start (setup n) a b) (span (setup n))) (!a) v
    ¬parse (sender n a b) 18 (fun j => x (j+↑(travel n b))) k (a::w)=true := by
  obtain ⟨u,g⟩ := generatedPair n a b
  have e : (sender n a b).E+epoch n b=age (count n) (payload n a b) := rawAge n a b
  rw [g] at e
  have h := address n a b
  dsimp only
  apply Queue.Binary.noHead e
  constructor
  · dsimp only
    rw [h,retarget,if_pos rfl,(tapValue n a b).2.1]
    cases a <;> decide
  intro i l
  dsimp only
  rw [readAt,retarget,if_neg (by omega),if_neg (by omega)]

end Rule30.Copper.Fuse
