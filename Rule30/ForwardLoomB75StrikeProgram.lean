import Rule30.ForwardLoomB75StrikeCommand

namespace Rule30.ForwardLoom.B75.Strike
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

def rest : List Cmd := List.replicate 29 (1,36) ++ [(4,36),(0,45),(6,45),(1,45),(1,40)]
def block (y : Row) := first (pack rest y)

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

theorem lengthRest : elapsed rest=509373 := by decide +kernel

theorem writes (m : Slot) (b : Bool) :
    execute rest (startPhase m b)=packet (Meter.tick b m) := by decide +revert +kernel

variable {x y : Row} {j : Int} {m : Slot}

theorem blockSame (l : j<0)
    (h : ∀r : Int,j+524288≤r → r<0 → x r=y r) :
    block x j=block y j := by
  apply firstSame l
  intro w p s
  apply packSame rest s
  intro r a t
  rw [lengthRest] at a
  exact h _ (by omega) t

def prefixRows : Nat → Row
  | 0 => fun _ => false
  | n+1 => block (prefixRows n)
def stock : Row := fun j =>
  if j<0 then prefixRows ((-j).toNat/524288+1) j else false

theorem stablePrefix (u v : Nat) (j : Int) (l : j<0)
    (a : -j≤524288*↑u) (b : -j≤524288*↑v) :
    prefixRows u j=prefixRows v j := by
  induction u generalizing v j with
  | zero => omega
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v =>
      rw [prefixRows,prefixRows]
      apply blockSame l
      intro k p q
      exact ih _ k q (by omega) (by omega)

theorem fixed : LeftEq stock (block stock) := by
  intro i hi
  rw [stock,if_pos hi,prefixRows]
  apply blockSame hi
  intro k l q
  rw [stock,if_pos q]
  exact stablePrefix _ _ _ q (by omega) (by omega)

def Base (x : Row) (m : Slot) := Held x stock (packet m)
def Ready (x : Row) (m : Slot) := begins x (pack rest stock) m

theorem Base.contact (g : Base x m) : Ready (run x 19) m :=
  Strike.contact (y:=control 36 (Meter.spins 34) (pack rest stock)) (m:=m)
    ⟨g.base.trans fixed,g.word⟩

theorem Ready.exec (g : Ready x m) (b : Bool) :
    Region (pin x b) 524269 (signal m b) ∧
      Base (run (pin x b) 524269) (Meter.tick b m) := by
  have r : Region (pin x b) 14896 (signal m b) :=
    (begins.flight g b).region (by decide) (by decide) (by decide) (fun _ => rfl)
      (by simp [signal]) (by decide)
  have a := extend (y:=stock) rest r (begins.result g b)
  rw [lengthRest,writes] at a
  exact a

theorem Ready.step (g : Ready x m) (b : Bool) :
    Ready (run (pin x b) 524288) (Meter.tick b m) := by
  have e := (g.exec b).2.contact
  rw [←run_add] at e
  exact e

theorem Ready.pass (g : Ready x m) : Ready (run x 524288) (Meter.tick false m) := by
  have e := g.step false
  rw [Contact.quiet g] at e
  exact e

theorem Ready.blank (g : Ready x m) : quiet x := by
  have e := (g.exec false).1.blank
  rw [Contact.quiet g] at e
  exact e

theorem Base.pass (g : Base x m) : Base (run x 524288) (Meter.tick false m) := by
  have a := (g.contact.exec false).2
  rw [Contact.quiet g.contact,←run_add] at a
  exact a

theorem Ready.allTicks (g : Ready x m) (b : Bool) (t : Nat) (h : t<524288) :
    alarm.fires (run (pin x b) t) ↔ t=959 ∧ signal m b :=
  (g.exec b).1.decode (g.step b).blank h

end Rule30.ForwardLoom.B75.Strike
