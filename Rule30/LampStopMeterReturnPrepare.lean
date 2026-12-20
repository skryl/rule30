import Rule30.LampStopMeterReturnStart

/-!
A scheduled receiver for an unmodified recurring-dispatch ray. Its
input parameter j selects a specific visit. Preparation uses the eastern
drive before that visit. The high bit read at the visit does not occur
in the landing strip, eight-cell adapter or decision rule.
-/
namespace Rule30.Grid.Revisit.Visit.Dispatch.Return
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open TwentyThree.ArrayBit.Parallel Field
open Machine.Finite.Beacon
open HiddenTile (Strip)
open HiddenTile.Restart (under Past)
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000
set_option Elab.async false

def length (j : Nat) := 2*(date j+4)
def port (j : Nat) := Landing.east (length j)
def pin (j : Nat) : Int := ↑(port j)+5
def offset (j : Nat) : Int := pin j-↑(date j)+35

def drive (a t : Nat) := (strip a t 35).toNat+2*(strip a t 34).toNat
def dock (j : Nat) (accept : Bool) : Row := fun i =>
  if i<↑(port j)-3 then
    under pilot (↑(port j)+1) 4 (Landing.target (length j) accept) i
  else
    (0x07:Nat).testBit (i-(↑(port j)-3)).toNat

def load (a j : Nat) (accept : Bool) : Row := fun i =>
  if i<pin j-↑(date j) then under (drive a) (pin j) (date j) (dock j accept) i
  else stock a (i-offset j)

variable {a j k t : Nat} {z : Int} {accept : Bool}

theorem preserve (a j t : Nat) (z : Int) (p : ↑t-35≤z) :
    run (load a j accept) t (z+offset j)=run (stock a) t z := by
  induction t generalizing z with
  | zero =>
    rw [run,run,load,if_neg (by unfold offset;omega),Int.add_sub_cancel]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,
      show z+offset j-1=z-1+offset j by omega,show z+offset j+1=z+1+offset j by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem rays (a j t r : Nat) (l : r≤35) :
    run (load a j accept) t (↑t-↑r+offset j)=strip a t r :=
  preserve _ _ _ _ (by omega)

theorem predicted (a j t : Nat) :
    Strip (Ruler.frame (load a j accept) t) (pin j-↑(date j)) 2 (drive a t) := by
  intro i l
  rw [Ruler.frame,drive]
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [show pin j-↑(date j)+↑(0:Nat)+↑t=↑t-↑(35:Nat)+offset j by unfold offset;omega,
      rays _ _ _ _ (by decide)]
    exact (by decide : ∀b c : Bool,b=(b.toNat+2*c.toNat).testBit 0) _ _
  rw [show pin j-↑(date j)+↑(1:Nat)+↑t=↑t-↑(34:Nat)+offset j by unfold offset;omega,
    rays _ _ _ _ (by decide)]
  exact (by decide : ∀b c : Bool,c=(b.toNat+2*c.toNat).testBit 1) _ _

theorem left (a j : Nat) (z : Int) (l : z<pin j) :
    run (load a j accept) (date j) z=dock j accept z := by
  apply rewind (M:=date j) (i:=pin j) (c:=drive a) _ _ z l
  · intro i g
    rw [run,load,if_pos g]
  intro t _
  rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero]
  exact predicted a j t

theorem input (h : a+17+j=sum false k) :
    run (load a j accept) (date j) (pin j)=odd ((k+1)/2) := by
  rw [←high h,←rays (accept:=accept) _ j _ _ (by decide),show
    (↑(date j):Int)-↑(35:Nat)+offset j=pin j by unfold offset;omega]

theorem live (h : a+17+j=sum false k) :
    Ready (run (load a j accept) (date j)) (port j) (odd k) (odd ((k+1)/2)) := by
  intro i l
  by_cases z : i<8
  · rw [left _ _ _ (by unfold pin;omega),dock,if_neg (by omega),
      show (↑(port j)-3+↑i-(↑(port j)-3):Int).toNat=i by omega]
    have t : ∀b d : Bool,∀r : Fin 8,(0x07:Nat).testBit r=(contact b d).testBit r := by decide
    exact t _ _ ⟨i,z⟩
  have e : (↑(port j):Int)-3+↑i=↑(date j)-↑(43-i:Nat)+offset j := by
    unfold offset pin;omega
  rw [e,rays _ _ _ _ (by omega),bits h _ (by omega)]
  have t : ∀b d : Bool,∀r : Fin 20,8≤r.val → (code b d).testBit (43-r.val)=(contact b d).testBit r :=
    by decide +kernel
  exact t _ _ ⟨i,l⟩ (by dsimp;omega)

theorem period (a j : Nat) (i : Int) (l : offset j+292<i) :
    load a j accept (i+20)=load a j accept i := by
  rw [load,load,if_neg (by unfold offset at *;omega),if_neg (by unfold offset at *;omega),
    show i+20-offset j=i-offset j+20 by omega,periodic _ _ (by omega)]

theorem tail (a j : Nat) : Past (load a j accept)
    (-4*↑(Landing.date (length j))-4*4-4*↑(date j)) := by
  have v : Past (Landing.target (length j) accept) (-4*↑(Landing.date (length j))) :=
    Machine.Finite.Beacon.Cap.outside (Landing.base (length j) accept) (Landing.date (length j))
  have q : Past (dock j accept) (-4*↑(Landing.date (length j))-4*4) := by
    intro i l
    rw [dock,if_pos (by omega)]
    have s := v.underneath (j:=↑(port j)+1) (by omega) pilot 4
    exact s i (by omega)
  intro i l
  rw [load,if_pos (by unfold pin;omega)]
  exact q.underneath (j:=pin j) (by unfold pin;omega) (drive a) (date j) i l

end Rule30.Grid.Revisit.Visit.Dispatch.Return
