import Rule30.CopperChantWire

/-! For every Latch payload the singleton executes a repeated 40-command triple. Extending it by a second high and blanks instead produces a live 48-cycle. -/
namespace Rule30.Copper.Chant
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
set_option Elab.async false
set_option maxRecDepth 4096

def program (P : Word) := Track.Latch.source P
def wait (n : Nat) := 40*(n+1)
def K (n : Nat) := wait n+10
def seedTape := Weave.input [false]
def extra (n : Nat) := seedTape++true::List.replicate (K n-9) false
def tape (n : Nat) (b : Bool) := if b then seedTape else extra n
def root (P : Word) (n : Nat) (b : Bool) := CTS.initial (program P) (tape n b)
def current (P : Word) (n : Nat) (b : Bool) := state (program P) (tape n b)
def calm (P : Word) : CTS.Config (program P) :=
  ⟨⟨2,by change 2<8;decide⟩,(program P).rules ⟨0,by change 0<8;decide⟩++(program P).rules ⟨0,by change 0<8;decide⟩⟩

variable (P : Word) (n : Nat)

theorem long : (extra n).length=K n := by
  rw [extra,List.length_append,List.length_cons,List.length_replicate,
    show seedTape.length=8 from rfl]
  unfold K;omega

private theorem emptyWrite (d : Code.Position (program P)) (t : Nat) :
    Code.emit d (List.replicate t false)=[] := by
  induction t generalizing d with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ,Code.emit,ih]
    rfl

theorem nextGeneration : current P n false (K n)=calm P := by
  change iterateSource CTS.next (CTS.initial (program P) (extra n)) (K n)=_
  rw [←long n]
  change iterateSource CTS.next (CTS.initial (program P) (extra n)) (CTS.initial (program P) (extra n)).tape.length=_
  rw [Code.cycle]
  unfold Code.pass calm
  congr 1
  · apply Fin.ext
    change (0+(extra n).length)%8=2
    rw [long]
    unfold K wait;omega
  have z : seedTape=[true,false,false,false,false,false,false,false] := rfl
  simp only [CTS.initial,extra,z,List.cons_append,List.nil_append,Code.emit,
    Bool.false_eq_true,if_false,if_true,emptyWrite,List.append_nil]
  congr 2
  apply Fin.ext
  simp [Code.shift,show (program P).size=8 from rfl]

def lift (s : CTS.Config (program [])) : CTS.Config (program P) := ⟨s.phase,s.tape⟩

def test (j : Nat) := iterateSource CTS.next (calm []) j

set_option maxHeartbeats 3000000 in
private theorem certificate :
    (test 48).tape=(calm []).tape ∧ (test 48).phase=(calm []).phase ∧
      ∀i : Fin 48, (test i.val).tape.head?=some true →
        (test i.val).phase.val≠5 :=
  by decide +kernel

theorem stableStep (s : CTS.Config (program []))
    (a : s.tape.head?=some true → s.phase.val≠5) :
    CTS.next (lift P s)=lift P (CTS.next s) := by
  obtain ⟨⟨i,g⟩,w⟩ := s
  cases w with
  | nil => rfl
  | cons b w =>
    cases b
    · rfl
    have v : i≠5 := a rfl
    change i<8 at g
    obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl :
      i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=6 ∨ i=7 := by omega
    all_goals rfl

theorem sameStep (j : Nat) (l : j≤48) :
    iterateSource CTS.next (calm P) j=lift P (test j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [plus,ih (by omega)]
    unfold test
    rw [plus]
    exact stableStep P (test j) (certificate.2.2 ⟨j,l⟩)

theorem spin : iterateSource CTS.next (calm P) 48=calm P := by
  rw [sameStep _ _ (by decide),lift,certificate.2.1,certificate.1]
  rfl

theorem turn (i : Nat) :
    iterateSource CTS.next (calm P) (48*i)=calm P := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.mul_succ,plus,ih,spin]

theorem back (j : Nat) :
    current P n false (K n+48*j)=calm P := by
  rw [current,state,plus]
  exact (congrArg (fun x => iterateSource CTS.next x (48*j)) (nextGeneration P n)).trans
    (turn P j)

theorem liveAll (b : Bool) (j : Nat) : live (program P) (tape n b) j := by
  cases b
  · intro i _ e
    have z := Siren.freeze (c:=current P n false i) e (K n+48*j-i)
    have t : current P n false (K n+48*j)=current P n false i := by
      unfold current state
      conv => lhs;rw [show K n+48*j=i+(K n+48*j-i) by omega,plus]
      exact z
    rw [back] at t
    change (current P n false i).tape=[] at e
    rw [←t] at e
    exact List.cons_ne_nil _ _ e
  exact fun i _ => Track.Latch.forever P (false,[false]) (by decide) i

theorem cycle (j : Nat) : current P n true (40*j)=Track.Latch.seed P :=
  Track.Latch.cycle P j

end Rule30.Copper.Chant
