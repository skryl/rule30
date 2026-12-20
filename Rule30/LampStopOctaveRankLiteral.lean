import Rule30.LampStopOctaveRankLiteralCheck
import Rule30.LampStopOctaveRankLiteralGate

/-!
The routed program with b=c=0 exposes three adjacent raw bits
followed by one at T+24. At T+26 the same four-cell format is
restored. Four successive operations use the previous result
at the same moving site. The first pair computes parity of all
four independent input bits. The second pair ends with a
conditional equality test.
-/
namespace Rule30.LampStop.Octave.Rank.Literal
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Half (clock)
open Half.Band (Layer Idle)
open TrackSpool.Quotient.Delay
open TrackSpool.Quotient.Delay.Pace
open Ruler (frame)

private theorem lap (k : Nat) : Layer clock 31 (bank k) 68=bank (k+1) := by
  have e := blocks ⟨k%2048,by omega⟩
  dsimp only [bank] at e
  rw [Nat.mod_mod,show k%2048%64=k%64 by omega,
    show (k%2048+1)%2048=(k+1)%2048 by omega,show (k%2048+1)%64=(k+1)%64 by omega] at e
  exact e

def table : Table where
  width := 31
  positive := by decide
  bank := bank
  bounded i := Nat.mod_lt _ (by decide)
  update := lap

variable {x : Row} {a d v w : Bool} {m : Nat}

theorem installed (z : Strip x (-31) 31 plate)
    (h : Idle clock x 0 (146+68*m)) (p : m%2048=index d v w%2048) :
    Strip (frame x (146+68*m)) (-31) 31 (base d v w) := by
  have g : Strip (frame x (146+68*m)) (-31) 31 (state (146+68*m)) :=
    (table.installed z h).1
  have e : state (146+68*m)=state (146+68*index d v w) := by
    unfold state bank
    rw [show (146+68*m)/68%2048=(146+68*index d v w)/68%2048 by omega,
      show (146+68*m)/68%64=(146+68*index d v w)/68%64 by omega,
      show (146+68*m)%68=(146+68*index d v w)%68 by omega]
  rw [e,indexed] at g
  exact g

def combined (a d v w : Bool) := 2^31*(Charge.word a%2^27)+base d v w
def pulse (a d v w e : Bool) :=
  Select.advance (HiddenTile.Cascade.change (combined a d v w) 39 e) 24

def pin (a v : Bool) := v ^^ !a
def parity (a d v w : Bool) := w ^^ d ^^ v ^^ a
def right (a d v : Bool) := pin a v ^^ (a && d)
def middle (a d v : Bool) := right a d v ^^ ((a ^^ d) && v)
def answer (a d v w : Bool) := w ^^ (!(v || (a ^^ d)))

def Stages (y : Row) (a d v w : Bool) :=
  Gate (frame y 24) (-31) w d (pin a v) ∧
  Triple (frame y 25) (-31) (op w d (pin a v)) (!d) (!(pin a v)) ∧
  Gate (frame y 26) (-31) (parity a d v w) (middle a d v) (right a d v) ∧
  Triple (frame y 27) (-31)
    (op (parity a d v w) (middle a d v) (right a d v)) (!(middle a d v)) (!(right a d v)) ∧
  frame y 28 (-31)=answer a d v w

private theorem verified (a d v w e : Bool) :
    let z := pulse a d v w e
    z.testBit 0=w ∧ z.testBit 1=d ∧ z.testBit 2=pin e v ∧ z.testBit 3=true ∧
    (Select.advance z 2).testBit 1=middle e d v ∧
    (Select.advance z 2).testBit 2=right e d v ∧
    (Select.advance z 2).testBit 3=true := by
  cases a <;> cases d <;> cases v <;> cases w <;> cases e <;> decide +kernel

theorem gate (z : Strip x (-31) 31 plate)
    (h : Idle clock x 0 (146+68*m))
    (r : Strip (frame x (146+68*m)) 0 (Charge.room a) (Charge.word a))
    (p : m%2048=index d v w%2048) :
    Strip (frame x (146+68*m)) (-31) 58 (combined a d v w) :=
  HiddenTile.Pace.join (installed z h p) (r.trim (m:=27) (by cases a <;> decide) rfl)
    (by cases d <;> cases v <;> cases w <;> decide)

theorem seat (z : Strip x (-31) 31 plate) : Strip x (-29) 29 Routed.plate := by
  intro i l
  rw [show (-29:Int)+↑i=(-31:Int)+↑(i+2:Nat) by omega]
  exact (z (i+2) (by omega)).trans
    ((by decide : ∀i : Fin 29,plate.testBit (i.val+2)=Routed.plate.testBit i.val) ⟨i,l⟩)

theorem clocked (p : m%2048=index d v w%2048) :
    m%1024=Routed.index false false d v%1024 := by unfold index at p;omega

theorem forced (g : Strip x (-31) 58 (combined a d v w)) (e : Bool) :
    Strip (frame (put x 8 e) 24) (-31) 10 (pulse a d v w e) :=
  Select.steps (HiddenTile.Cascade.edit g 39 e) 24

theorem execute {e : Bool} (g : Strip (frame x 24) (-31) 10 (pulse a d v w e)) :
    Stages x e d v w := by
  obtain ⟨i,j,k,l,u,r,s⟩ := verified a d v w e
  have f : Gate (frame x 24) (-31) w d (pin e v) :=
    ⟨⟨(g 0 (by decide)).trans i,(g 1 (by decide)).trans j,(g 2 (by decide)).trans k⟩,
      (g 3 (by decide)).trans l⟩
  have z := Select.steps g 2
  have t := f.twice
  rw [←Ruler.add] at t z
  have h : Gate (frame x 26) (-31) (parity e d v w) (middle e d v) (right e d v) := by
    refine ⟨⟨t.trans ?_,(z 1 (by decide)).trans u,(z 2 (by decide)).trans r⟩,
      (z 3 (by decide)).trans s⟩
    cases e <;> cases d <;> cases v <;> cases w <;> rfl
  have q := f.next
  have b := h.next
  have p := h.twice
  rw [←Ruler.add] at q b p
  refine ⟨f,q,h,b,p.trans ?_⟩
  cases e <;> cases d <;> cases v <;> cases w <;> rfl

theorem handoff (z : Strip x (-31) 31 plate)
    (h : Idle clock x 0 (146+68*m))
    (r : Strip (frame x (146+68*m)) 0 (Charge.room a) (Charge.word a))
    (p : m%2048=index d v w%2048) :
    let y := frame x (146+68*m)
    Routed.Run y a false false d v ∧ Stages y a d v w ∧
    ∀e,Routed.Run (put y 8 e) e false false d v ∧ Stages (put y 8 e) e d v w := by
  have s := seat z
  have u := clocked p
  obtain ⟨_,_,f,q⟩ := Routed.handoff s h r u
  have g := gate z h r p
  have t := execute (forced g a)
  rw [Rank.ordinary (Next.first (Routed.seat s) h r (Routed.clocked u))] at t
  exact ⟨f,t,fun e => ⟨q e,execute (forced g e)⟩⟩

end Rule30.LampStop.Octave.Rank.Literal
