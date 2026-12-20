import Rule30.LampStopBorrowToggleContactCheck

/-!
An isolated raw bit at site 7 starts a stationary controller.
The entire western input is common to both values of the bit.
All cells farther east are unrestricted, and any prepared continuation
can be installed below the returned register.
-/
namespace Rule30.LampStop.Borrow.Toggle.Contact
open HiddenTile (Strip)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def last (y : Row) (b : Bool) := plant (pulse false b 2) (face (initial b) y)
def middle (y : Row) (b : Bool) := plant (pulse false b 1) (last y b)
def hold (y : Row) (b : Bool) := plant (idle b) (middle y b)
def lower (y : Row) (b : Bool) := block (lane b) 12 1 (hold y b)
def target (y : Row) (b : Bool) := block (header b) 13 5 (lower y b)
def launch (y : Row) := target y false

variable {x y : Row} {b : Bool}

theorem last_sites (y : Row) (b : Bool) :
    Strip (last y b) (-23) 24 (pulse false b 2).bits :=
  sites (y:=face (initial b) y) (fun _ _ => rfl)

theorem middle_sites (y : Row) (b : Bool) :
    Strip (middle y b) (-23) 24 (pulse false b 1).bits :=
  sites (y:=last y b) (fun _ _ => rfl)

theorem hold_sites (y : Row) (b : Bool) :
    Strip (hold y b) (-23) 24 (idle b).bits :=
  sites (y:=middle y b) (fun _ _ => rfl)

theorem lower_sites (y : Row) (b : Bool) : Strip (lower y b) (-11) 16 (lane b).bits :=
  block_sites _ _ _ _

theorem last_common (y : Row) (b : Bool) : ∀i,i< -23 → last y false i=last y b i :=
  inner b false 2 (by decide) _ _ (face_sites (initial false) y) (face_sites (initial b) y)
    (fun i l => by rw [face,face,if_pos l,if_pos l])

theorem middle_common (y : Row) (b : Bool) : ∀i,i< -23 → middle y false i=middle y b i :=
  inner b false 1 (by decide) _ _ (last_sites y false) (last_sites y b) (last_common y b)

theorem hold_common (y : Row) (b : Bool) : ∀i,i< -23 → hold y false i=hold y b i :=
  (inner b false 0 (by decide)).change (equal false) (equal b) _ _
    (middle_sites y false) (middle_sites y b) (middle_common y b)

theorem lower_common (y : Row) (b : Bool) : ∀i,i< -11 → lower y false i=lower y b i := by
  intro i l
  rw [lower,lower,block,block,if_pos (by omega),if_pos (by omega)]
  exact Quint.Wire.link (j:=1) (end_link b) (hold_sites y false) (hold_sites y b)
    (hold_common y b) i l

theorem independent (y : Row) (b : Bool) : ∀i,i<7 → launch y i=target y b i := by
  intro i l
  rw [launch,target,target,block,block]
  split
  · rename_i g
    exact Quint.Wire.link (j:=5) (start_link b) (lower_sites y false) (lower_sites y b)
      (lower_common y b) i g
  exact (common b ⟨(i+8).toNat,by omega⟩).symm

theorem input (h : ∀i,i<7 → x i=launch y i) (e : x 7=b) :
    ∀i,i<8 → x i=target y b i := by
  intro i l
  by_cases q : i<7
  · exact (h i q).trans (independent y b i q)
  rw [show i=7 by omega,e]
  exact (header_pin b).symm

theorem relay (h : ∀i,i<7 → x i=launch y i) (e : x 7=b) :
    ∀i,i<5 → run x 13 i=lower y b i :=
  advance (j:=5) (header_valid b) (by decide) (input h e)

theorem stationary (h : ∀i,i<7 → x i=launch y i) (e : x 7=b) :
    Fits (run x 25) (hold y b) := by
  rw [show 25=13+12 by decide,run_add]
  intro i l
  exact advance (j:=1) (y:=hold y b) (lane_valid b) (by decide) (relay h e) i (by omega)

theorem second (h : ∀i,i<7 → x i=launch y i) (e : x 7=b) :
    Fits (run x 49) (middle y b) := by
  rw [show 49=25+24 by decide,run_add]
  exact step (stationary h e) (idle_valid b)

theorem third (h : ∀i,i<7 → x i=launch y i) (e : x 7=b) :
    Fits (run x 73) (last y b) := by
  rw [show 73=49+24 by decide,run_add]
  exact step (second h e) (valid false b 1)

theorem enter (h : ∀i,i<7 → x i=launch y i) (e : x 7=b) :
    Fits (run x 97) (face (initial b) y) := by
  rw [show 97=73+24 by decide,run_add]
  exact step (third h e) (valid false b 2)

end Rule30.LampStop.Borrow.Toggle.Contact
