import Rule30.TrackSpoolSpindleCause
import Rule30.TrackSpoolSwitchFixed

/-!
The transport agrees with the leading full words of actual epochs
of the fixed eight-rule source, through all the initial phase-zero
thinnings. The next high phase can require a different appendant.
-/
namespace Rule30.TrackSpool.Spindle
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000

def payload (P : Word) (u : Word) :=
  Weave.middle (u.flatMap ((Track.machine P).compile.write false))

theorem records (P u : Word) : payload P u=u.flatMap output := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [payload,List.flatMap_cons,Weave.middle,List.flatMap_append]
    change Weave.middle ((Track.machine P).compile.write false a)++payload P u=_
    rw [ih,List.flatMap_cons]
    cases a <;> rfl

theorem shape (P u : Word) (k : Nat) (a : Bool) (v : Word)
    (l : Switch.round P u k=(false,a::v)) :
    let c := Switch.source P u
    Code.epoch c (2*k)=⟨Weave.slot false,Weave.input (a::v)⟩ ∧
    Code.epoch c (2*k+1)=⟨Weave.slot false,(a::v).flatMap output⟩ ∧
    Code.epoch c (2*k+2)=⟨Weave.slot (decide ((a::v).length%2=1)),
      Weave.input (Track.thin (a::v))⟩ := by
  have g := Switch.epoch P u k false
  have z := Switch.epoch P u k true
  have d := Switch.epoch P u (k+1) false
  have r : Switch.round P u (k+1)=
      (decide ((a::v).length%2=1),Track.thin (a::v)) := by
    change (Track.machine P).turn (Switch.round P u k)=_
    rw [l,Track.halve]
  rw [l] at g z
  rw [r,Nat.mul_succ] at d
  refine ⟨g,?_,d⟩
  rw [←records P]
  exact z

theorem selected (P : Word) (a : Bool) (w : Word) {k m : Nat}
    (l : (a::w).length=2^k*m) : ∃v,Switch.round P (a::w) k=(false,a::v) := by
  obtain ⟨u,g,_,h⟩ := Track.down P (a::w) k m l
  have e := h 0
  rw [Nat.mul_zero] at e
  cases u with
  | nil => simp at e
  | cons b v =>
    have y : b=a := Option.some.inj e
    subst b
    exact ⟨v,g⟩

def actual (u : Word) (k : Nat) :=
  let c := CTS.initial Track.Fixed.source (Weave.input u)
  iterateSource CTS.next c (Code.elapsed c k)

theorem Live.prefix (h : Live x j a) (w : Word) {k m : Nat}
    (l : (a::w).length=2^k*m) :
    let s := actual (a::w) (2*k)
    let t := actual (a::w) (2*k+1)
    let u := actual (a::w) (2*k+2)
    s.phase=Weave.slot false ∧ t.phase=Weave.slot false ∧
    s.tape.take 8=paper (frame x (14*k)) (axis j k) 8 ∧
    t.tape.take 12=paper (frame x (14*k+7)) (axis j k-14) 12 ∧
    u.tape.take 8=paper (frame x (14*k+14)) (axis j k-24) 8 := by
  obtain ⟨v,g⟩ := selected Track.Fixed.P a w l
  obtain ⟨s,t,u⟩ := shape Track.Fixed.P (a::w) k a v g
  obtain ⟨r,q,p⟩ := h.bytes k
  have eq (n : Nat) : actual (a::w) n=Code.epoch (Switch.source Track.Fixed.P (a::w)) n :=
    Code.source _ _
  dsimp only
  rw [eq,eq,eq,s,t,u,r.literal,q.literal,p.literal]
  have h1 : ∀z : Word,(Weave.input (a::z)).take 8=input a := by
    intro z;cases a <;> rfl
  have h2 : ((a::v).flatMap output).take 12=output a := by cases a <;> rfl
  refine ⟨rfl,rfl,h1 _,h2,?_⟩
  cases v <;> exact h1 _

end Rule30.TrackSpool.Spindle
