import Rule30.MovingReelDrive

/-! Equal-duration exits from the register into a fully generated
three-input return. The choice uses the final two raw letters. -/
namespace Rule30.MovingReel
open HiddenTile
open HiddenTile.Restart (under)
open Packet Plan.Packed
open Routing.Op (readied)

def nozzle (u : Bool) : Nat := if u then 0x2cd72 else 0x2facb

def encode (u : Bool) : Holly.Map := fun i =>
  if u then [0,5,0,7,0,0,0,4][i.val]! else recode false i

def socket (u : Bool) (s : Register) :=
  Holly.apply twin (Holly.entry (encode u (digits s.a s.b s.c)))

def branch (u : Bool) (s : Register) := if u then s.c else s.b || !s.c

def strip (u : Bool) (y : Row) : Row := fun j =>
  if j< -25 then under (pair (nozzle u)) (-10) 15 (fun i => y (i+6)) j
  else (nozzle u).testBit (j+25).toNat

def entry (u : Bool) (p : Modes) :=
  Holly.write (encode u) (Holly.load twin (strip u (drive p 0)))

def Reload (x : Row) (u : Bool) (p : Modes) (s : Register) :=
  Holly.Held x (strip u (drive p 0)) (socket u s)

def hand (s : Register) := join 1 4 15 (pins s.a s.b s.c)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem facts (u : Bool) (s : Register) (h : branch u s=true) :
    let w := Holly.width (socket u s)
    let z := join 1 25 (nozzle u) (Holly.data (socket u s))
    8≤w ∧ same z (nozzle u) 15=true ∧
      ∀ v : Fin 16, agree 7 (evolve (join 1 (25+w) z v.val) 15) (hand s)=true := by
  cases s;decide +revert +kernel

theorem drive.header (p : Modes) : Has (drive p 0) (-4) 4 15 := by
  have r : (device false).Present (drive p 0) := (readied (device.safe _) (drive.load p 0)).1
  intro i l
  have a : ∀ j : Fin 4,(device false).bits.testBit (18+j.val)=(15:Nat).testBit j.val :=
    by decide
  rw [←a ⟨i,l⟩,r _ (by change 18+i<22;omega)]
  congr 1
  change (-22:Int)+↑(18+i)= -4+↑i
  omega

variable {u : Bool} {x : Row} {p : Modes} {s : Register}

theorem Reload.live (h : Reload x u p s) (g : branch u s=true) :
    Running (exitRow x) p s := by
  have a : Has x (-25) 25 (nozzle u) := by
    intro i l
    rw [h.base _ (by omega),strip,if_neg (by omega)]
    congr 1
    omega
  have b := a.append h.word
  obtain ⟨w,t,z⟩ := facts u s g
  have e := deliver (d:=-10) (t:=15) (u:=nozzle u)
    (y:=fun j => drive p 0 (j+6)) (x:=x) (n:=25+Holly.width (socket u s))
    (z:=join 1 25 (nozzle u) (Holly.data (socket u s)))
    (by rw [show (-10:Int)-↑(15:Nat)= -25 by decide]; exact b) (by
      intro j hj
      rw [h.base _ (by omega),strip,if_pos (by omega)]) t (by omega)
  obtain ⟨v,d⟩ := extra b 4
  have word : Has (run x 15) (-10) 7 (hand s) :=
    (d.after (m:=7) 15 (by omega)).replace (by decide) (z v)
  obtain ⟨r,q⟩ := Has.split (m:=3) word
  constructor
  · intro i hi
    by_cases l : i< -4
    · simpa [exitRow] using e (i-6) (by omega)
    have k := (r (i+4).toNat (by omega)).symm.trans (drive.header p (i+4).toNat (by omega))
    rw [show (-4:Int)+↑(i+4).toNat=i by omega,
      show (-10:Int)+↑(i+4).toNat=i-6 by omega] at k
    exact k
  intro i hi
  rw [q i hi,exitRow]
  congr 1
  omega

theorem receiveRegister (g : Holly.Packet x (entry u p) (digits s.a s.b s.c))
    (l : branch u s=true) : Running (exitRow (Recurrent.frame x 794)) p s := by
  have q := Holly.Packet.run (f:=encode u) (y:=Holly.load twin (strip u (drive p 0))) g
  have r := Holly.Held.step (a:=twin) (y:=strip u (drive p 0))
    (i:=Holly.entry (encode u (digits s.a s.b s.c))) q
  rw [←Recurrent.frame_add,show 792+Holly.cost twin=794 by decide] at r
  exact Reload.live r l

end Rule30.MovingReel
