import Rule30.DoubleRelayBobbinTrackHeddleFeedReplay

/-! In a full 11-tick return, combine the generated command on site 9 with the physical register on site 2. Six opcode cells fix the operation. All remaining eastern cells are unconstrained. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit inspect interior)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Fir (view view_run)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Logic
open Packet (Has)
open Center.Reverse (word short)
open Plan.Packed (join)

def code (m : Fin 5) : Nat := [8,48,60,0,54][m.val]!
def eval (m : Fin 5) (a b : Bool) : Bool := match m.val with
  | 0 => a ^^ b
  | 1 => !(a || b)
  | 2 => a || b
  | 3 => !a && b
  | _ => a || !b

def plug (m : Fin 5) (a : Bool) : Plug := (7,code m+a.toNat)

private theorem check : ∀m : Fin 5, ∀a b : Bool, ∀z : Fin 16,
    (Link.next (join 1 8 (join 1 7 (plug m a).2 b.toNat) z.val)).testBit 0=eval m a b := by
  decide +kernel

variable {x : Row} {m : Fin 5} {a : Bool}
theorem register (p : Has x 2 7 (plug m a).2) : x 2=a := by
  have h : (plug m a).2.testBit 0=x 2 := p 0 (by decide)
  rw [←h]
  exact (show ∀v : Fin 5,∀d : Bool,(plug v d).2.testBit 0=d by decide +kernel) m a

theorem result (h : Ready x) (p : Has x 2 7 (plug m a).2) :
    run x 11 2=eval m a (x 9) := by
  have q : Has x (2+↑(7:Nat)) 1 (x 9).toNat := by
    intro j l
    rw [show j=0 by omega,show (2:Int)+↑(7:Nat)+↑(0:Nat)=9 by decide]
    cases x 9 <;> decide
  have r : Has x (2+↑(7+1:Nat)) 4 (word x 10 4) := fun _ l => Center.word_bit _ _ l
  have d := Link.advance (n:=1) h ((p.append q).append r) 0 (by decide)
  exact d.symm.trans (check m a (x 9) ⟨word x 10 4,short x 10 4⟩)

/-- Both interventions may be made at the instant of arrival.
No assumption on the unmodified eastern continuation is used. -/
def put (x : Row) (u v : Bool) : Row := fun j =>
  if j=2 then u else if j=9 then v else x j

theorem intervene (h : Ready x) (p : Has x 2 7 (plug m a).2) (u v : Bool) :
    run (put x u v) 11 2=eval m u v := by
  have g : Ready (put x u v) := h.replace fun j l => by
    rw [put,if_neg (by omega),if_neg (by omega)]
  have r : Has (put x u v) 2 7 (plug m u).2 := by
    intro j l
    rw [put,if_neg (show (2:Int)+↑j≠9 by omega),←p j l]
    have z : ∀k : Fin 7,∀o : Fin 5,∀d e : Bool,(plug o d).2.testBit k.val=
        if k.val=0 then d else (plug o e).2.testBit k.val := by decide +kernel
    simp only [show (2: Int)+↑j=2 ↔ j=0 by omega]
    exact z ⟨j,l⟩ m u a
  rw [result g r,put,if_neg (by decide),if_pos rfl]

variable (m : Fin 5) (a : Bool)
theorem live {p : CTS.Program} {w : Word} (h : Reader.Live p w) (i : Nat) :
    let y := start p w i (plug m a)
    y 2=a ∧ y 9=heads p w i ∧ run y 11 2=eval m a (heads p w i) ∧
      ∀u v,run (put y u v) 11 2=eval m u v := by
  intro y
  have r : Ready y := ready ..
  have l : Has y 2 7 (plug m a).2 := fun k g => (loaded p w i (plug m a) k g).symm
  have b : y 9=heads p w i := delivered i (plug m a) h
  exact ⟨register l,b,by rw [result r l,b],intervene r l⟩

theorem twin (b e : Bool) :
    let y := Bridge.receive (plug m a) b e
    y 2=a ∧ y 9=(b ^^ e) ∧ run y 11 2=eval m a (b ^^ e) := by
  intro y
  have r : Ready y := Bridge.armed ..
  have l : Has y 2 7 (plug m a).2 := Bridge.pre (plug m a) b e
  have d : y 9=(b ^^ e) := Bridge.output (plug m a) b e
  exact ⟨register l,d,by rw [result r l,d]⟩

theorem changed (b : Bool) :
    let x := Bridge.board (plug 0 a) b
    run x 7174 2=(a ^^ b) ∧
      run (Quiet.Beam.veto x 2776 4396) 4398 2=(!(a ^^ b)) := by
  have c := (twin 0 a b false).2.2
  rw [Bridge.unchanged,←run_add,Bool.xor_false] at c
  have d := (twin 0 a b true).2.2
  rw [Bridge.receive,Bridge.during,if_pos rfl,←run_add,Bool.xor_true,
    show eval 0 a (!b)=(!(a ^^ b)) by cases a <;> cases b <;> rfl] at d
  exact ⟨c,d⟩

end Logic

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
