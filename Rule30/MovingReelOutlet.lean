import Rule30.MovingReelRaw

/-! Two exits of the same width and duration. The raw source letters
choose one exit. Once the physical gate forms, all three input sites
may be reassigned independently of that choice. -/
namespace Rule30.MovingReel
open Packet Plan.Packed HiddenTile

def key (u : Bool) : Nat := if u then 0x2df632 else 0x2fac9

def pad (u : Bool) : Row := fun j => (key u).testBit (j+25).toNat

def recode (u : Bool) : Holly.Map := fun i =>
  (if u then [0,0,4,3,0,5,7,6] else [0,0,7,6,5,0,4,3])[i.val]!

def twin : Holly.Code := [0,0]

def port (u : Bool) (i : Holly.Value) :=
  Holly.apply twin (Holly.entry (recode u i))

def outlet (u : Bool) := Holly.write (recode u) (Holly.load twin (pad u))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
private theorem widthAndData : ∀ u a b c : Bool, (b=false → c=u) →
    let p := port u (digits a b c)
    let w := Holly.width p
    8≤w ∧ ∀ z : Fin 16,
      agree 7 (evolve (join 1 (25+w) (join 1 25 (key u) (Holly.data p)) z.val) 15)
        (raw a b c)=true := by decide +kernel

variable {x : Row} {u a b c : Bool}

theorem openPort (h : Holly.Held x (pad u) (port u (digits a b c))) (l : b=false → c=u) :
    Triple (run x 15) (-6) a b c := by
  have r : Has x (-25) 25 (key u) := by
    intro i hi
    rw [h.base _ (by omega),pad]
    congr 1
    omega
  have v := widthAndData u a b c l
  obtain ⟨s,w⟩ := extra (r.append h.word) 4
  exact (w.after (m:=7) 15 (by have := v.1;omega)).replace (by decide) (v.2 s)

theorem discharge (h : Holly.Packet x (outlet u) (digits a b c)) (l : b=false → c=u) :
    Triple (run (Recurrent.frame x 794) 15) (-6) a b c := by
  have q := Holly.Packet.run (f:=recode u) (y:=Holly.load twin (pad u)) h
  have r := Holly.Held.step (a:=twin) (y:=pad u) (i:=Holly.entry (recode u (digits a b c))) q
  rw [←Recurrent.frame_add,show 792+Holly.cost twin=794 by decide] at r
  exact openPort r l

end Rule30.MovingReel
