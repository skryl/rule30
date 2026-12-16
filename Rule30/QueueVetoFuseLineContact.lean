import Rule30.QueueVetoFuseLineSwitch
import Rule30.QueueVetoFuseLineRelay

/-! The loaded dual-departure circuit revisited after an arbitrarily
long run. At the current admission the one changed site is sufficient
to request the early path. A single diagnostic change to the idle
branch launches exactly that path, including the outgoing interface. -/
namespace Rule30.QueueVeto.FuseLine
open Rotor.Front.Pair.Compass.Queue.Flare
open Drift.Meet (Sent selected pos station basePos incoming mask)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (slide slideRun slideWord)
open Mill.Socket (bare)
open Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay (Contact)
open Center.Reverse (word)
set_option maxRecDepth 4096
set_option Elab.async false

variable {x : Row} {p n u v : Nat}

def lane (q : Int) : Int := 600+858*q

theorem present (g : Sent x p) (l : 0<n) :
    live (run x (duration n)) (lane (↑p-↑n)) := by
  let s := lane (↑p-↑n)
  let y := slide (run x (duration n-19)) (s-2)
  have h := g.leaves.flight (66*n-2)
  rw [←run_add,show 33+26*(66*n-2)=duration n-19 by unfold duration;omega,
    show Mill.base (station p)-13*↑(66*n-2:Nat)=9+(s-2) by
      unfold Mill.base station s lane;omega,
    decide_eq_false (by omega : (66*n-2)%2≠1),Bool.false_xor] at h
  have c : Contact y false := by
    apply Cut.contact (b:=false)
    rw [Cut.PulseAt,show y=slide (run x (duration n-19)) (s-2) from rfl,slideWord]
    refine ⟨?_,h.2⟩
    intro j b
    rw [slide,h.1 _ (by omega)]
    congr 1;omega
  have a := incoming c (t:=19) (by decide)
  rw [Band,show center 9 19=0 by decide,
    show run y 19=slide (run x (duration n)) (s-2) by
      unfold y;rw [slideRun,←run_add,show duration n-19+19=duration n by unfold duration;omega]] at a
  let z := run x (duration n)
  have e := (by decide +kernel : ∀ i : Fin 16,(mask 19).testBit i.val=true →
      i.val.testBit 0=true ∧ i.val.testBit 1=false ∧ i.val.testBit 2=false)
    ⟨word (slide z (s-2)) 0 4,Center.Reverse.short ..⟩ a.2
  dsimp only at e
  rw [Center.word_bit _ _ (show 0<4 by decide),Center.word_bit _ _ (show 1<4 by decide),
    Center.word_bit _ _ (show 2<4 by decide),slide,slide,slide,
    show 0+↑(0:Nat)+(s-2)=s-2 by omega,show 0+↑(1:Nat)+(s-2)=s-1 by omega,
    show 0+↑(2:Nat)+(s-2)=s by omega] at e
  change live z s
  refine ⟨?_,e.2.2⟩
  intro i b
  by_cases d : i<s-2
  · have f := a.1 (i-(s-2)) (by omega)
    rw [slide,Int.sub_add_cancel] at f
    exact f.trans (same (by unfold phase;omega))
  rcases (show i=s-2 ∨ i=s-1 by omega) with rfl|rfl
  · rw [e.1,same (j:=64) (by omega)];decide
  rw [e.2.1,same (j:=65) (by omega)];decide

theorem send (g : live x (lane ↑u)) (l : 0<u) :
    First x 600 (duration u) ∧ live (run x (duration u)) 600 := by
  have z := repeatHop g (n:=66*u) (by omega)
  rw [show lane ↑u-13*↑(66*u:Nat)=600 by unfold lane;omega,
    show 26*(66*u)=duration u by unfold duration;omega] at z
  exact z

def admitted (n u v : Nat) (a : Bool) (tail : Row) :=
  run (setup (n+u) (n+v) a tail) (duration n)

variable (a : Bool) (tail : Row)

theorem arrival (l : 0<n) (h : u<v) :
    live (admitted n u v a tail) (lane ↑(if a then u else v)) := by
  have z := present (source (u:=n+u) (v:=n+v) a tail (by omega)) l
  rw [show (↑(if a then n+u else n+v):Int)-↑n=↑(if a then u else v) by
    cases a <;> simp <;> omega] at z
  exact z

theorem current (l : 0<n) (h : u<v) :
    pristine (admitted n u v a tail) (lane ↑u) ∧
    admitted n u v a tail (lane ↑u)=(!a) := by
  have z := arrival a tail l h
  cases a
  · change live (admitted n u v false tail) (lane ↑v) at z
    refine ⟨?_,?_⟩
    · intro i e
      rw [z.1 _ (by unfold lane at *;omega)]
      exact same (by unfold lane;omega)
    rw [z.1 _ (by unfold lane;omega),same (j:=66) (by unfold lane;omega)]
    decide
  exact z

theorem successor (l : 0<n) (r : 0<u) (h : u<v) :
    let x := admitted n u v a tail
    let d := duration (if a then u else v)
    First x 600 d ∧ live (run x d) 600 :=
  send (arrival a tail l h) (by split <;> omega)

theorem advance (l : 0<n) (r : 0<u) (h : u<v) :
    let y := Copy.flip (admitted n u v false tail) (lane ↑u)
    First y 600 (duration u) ∧ live (run y (duration u)) 600 := by
  have z := current false tail l h
  refine send ⟨?_,?_⟩ r
  · intro i e
    rw [Copy.flip,if_neg (by omega)]
    exact z.1 _ e
  rw [Copy.flip,if_pos rfl,z.2];rfl

end Rule30.QueueVeto.FuseLine
