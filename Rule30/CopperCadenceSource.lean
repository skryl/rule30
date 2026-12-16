import Rule30.CopperChantResult
import Rule30.DoubleRelayBobbinTrackLatchFixed

/-! After the high-then-blank prefix, a phase-two copy pass returns a supplied input to ordinary phase zero. Only the original eight Latch appendants are used. -/
namespace Rule30.Copper.Cadence
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (K wait seedTape extra delta)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

def word (z : Word) := (false::z)++[false]
def script (z : Word) := Weave.input (false::z)++List.replicate 6 false
def request (n : Nat) (z : Word) := extra n++script z
def input (n : Nat) (z : Word) (b : Bool) := if b then seedTape else request n z
def start (P : Word) (n : Nat) (z : Word) (b : Bool) := CTS.initial (Chant.program P) (input n z b)
def stateAt (P : Word) (n : Nat) (z : Word) (b : Bool) := state (Chant.program P) (input n z b)
def tail : Word :=
  [false,false,false,false,false,false]++
  [false,false,true,false,false,false,false,false,false,false,false,false]++
  [false,false,true,false,false,false,false,false,false,false,false,false]
def codes (z : Word) := Weave.input (false::z)++tail
def two (P : Word) : Code.Position (Chant.program P) := ⟨2,by change 2<8;decide⟩
def staged (P z : Word) : CTS.Config (Chant.program P) := ⟨two P,codes z⟩
def startAt (n : Nat) (z : Word) := K n+(codes z).length

variable (P : Word) (n : Nat) (z : Word)

theorem length : (codes z).length=8*(z.length+1)+30 := by
  rw [codes,List.length_append,Weave.length,List.length_cons]
  rfl

theorem pass :
    stateAt P n z false (K n)=staged P z := by
  let x := CTS.initial (Chant.program P) (extra n)
  have a : Code.pass x=Chant.calm P := by
    rw [←Code.cycle,show x.tape.length=K n from Chant.long n]
    exact Chant.nextGeneration P n
  have p := Code.passBy (p:=Chant.program P) x.phase (extra n) (script z)
  rw [Chant.long] at p
  have b : Code.shift x.phase (K n)=two P := by
    apply Fin.ext
    change (0+K n)%8=2
    unfold K wait;omega
  have d : Code.emit x.phase (extra n)=(Chant.calm P).tape := congrArg CTS.Config.tape a
  rw [b,d,script,List.append_assoc] at p
  have u : List.replicate 6 false++(Chant.calm P).tape=tail := rfl
  rw [u] at p
  exact p

theorem toInput (w : Word) :
    Code.emit (two P) (Weave.input w)=Weave.input w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have l : Code.shift (two P) (Weave.letter b).length=two P := by
      apply Fin.ext
      change (2+(Weave.letter b).length)%8=2
      cases b <;> rfl
    have g : Code.emit (two P) (Weave.letter b)=Weave.letter b := by cases b <;> rfl
    rw [Weave.input,List.flatMap_cons,←Weave.input,Eight.emit.append,l,ih,g]

theorem transfer :
    iterateSource CTS.next (staged P z) (codes z).length=Track.Latch.initial P (word z) := by
  have h := Code.cycle (staged P z)
  change iterateSource CTS.next (staged P z) (codes z).length=
    (⟨Code.shift (two P) (codes z).length,Code.emit (two P) (codes z)⟩ : CTS.Config _) at h
  have t : Code.shift (two P) (codes z).length=⟨0,by change 0<8;decide⟩ := by
    apply Fin.ext
    change (2+(codes z).length)%8=0
    rw [length];omega
  have a : Code.shift (two P) (Weave.input (false::z)).length=two P := by
    apply Fin.ext
    change (2+(Weave.input (false::z)).length)%8=2
    rw [Weave.length];omega
  have f : Code.emit (two P) tail=Weave.input [false] := by
    have g : Code.shift (two P) 8=two P := by
      apply Fin.ext
      change (2+8)%8=2
      rfl
    have d : Code.shift (two P) 20=⟨6,by change 6<8;decide⟩ := by
      apply Fin.ext
      change (2+20)%8=6
      rfl
    simp only [tail,List.cons_append,List.nil_append,Code.emit,if_true,if_false,
      Bool.false_eq_true,List.append_nil,Code.add]
    rw [g,d]
    rfl
  have u : Weave.input (word z)=Weave.input (false::z)++Weave.input [false] :=
    List.flatMap_append
  rw [h,t,codes,Eight.emit.append,a,toInput,f,←u]
  rfl

theorem resumed :
    stateAt P n z false (startAt n z)=Track.Latch.initial P (word z) := by
  unfold stateAt state startAt
  rw [plus]
  have h : iterateSource CTS.next (start P n z false) (K n)=staged P z := pass P n z
  change iterateSource CTS.next (iterateSource CTS.next (start P n z false) (K n)) _=_
  rw [h,transfer]

end Rule30.Copper.Cadence
