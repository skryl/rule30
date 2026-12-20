import Rule30.LampStopMeterLine

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

/-!
Arbitrary independent instructions stand to the east of the receiver.
Each slot holds the full 800-ray arithmetic instruction and a 56-ray
switch. The switch costs three pulses on an incoming calculation.
Clearing just its eleventh cell from the west instead starts a fresh
calculation, irrespective of the continuation beyond the switch.
-/

namespace Field.Machine.Finite.Beacon.Station
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

structure Digit where
  a : Bool
  b : Bool
  op : Mode
  deriving DecidableEq

abbrev Program := Nat → Digit

def Digit.word (d : Digit) := command d.a d.b d.op
def Digit.next (d : Digit) (c : Bool) := Parallel.carry c d.a d.b
def Digit.toll (d : Digit) (c : Bool) := 29 + delay d.op (sum c d.a d.b)
def Digit.raw (d : Digit) := prefixTape d.word empty

def edge (k : Nat) := 20+856*k
def trigger (k : Nat) : Int := ↑(edge k)+811

def key (b : Bool) : Nat := if b then 0xf883e28f8a3e28 else 0xf8a3e28f8a3e28

def record (d : Digit) (q : Bool) (r : Nat) :=
  if r<800 then d.raw (799-r) else (key q).testBit (855-r)

def board (p : Program) (q : Bits) : Row := fun j =>
  if j≤20 then wallpaper j
  else
    let i := (j-21).toNat
    record (p (i/856)) (q (i/856)) (i%856)

theorem slot (p : Program) (q : Bits) (k r : Nat) (l : r<856) :
    board p q (↑(edge k)+1+↑r)=record (p k) (q k) r := by
  rw [board,if_neg (by unfold edge;omega)]
  dsimp only
  rw [show ((↑(edge k):Int)+1+↑r-21).toNat/856=k by unfold edge;omega,
      show ((↑(edge k):Int)+1+↑r-21).toNat%856=r by unfold edge;omega]

theorem pin (p : Program) (q : Bits) (k : Nat) : board p q (trigger k)=(!q k) := by
  rw [trigger,show (↑(edge k):Int)+811=↑(edge k)+1+↑(810:Nat) by omega,
    slot _ _ _ _ (by decide)]
  cases q k <;> rfl

theorem independent (p : Program) (q s : Bits) (j : Int) (l : ∀m,j≠trigger m) :
    board p q j=board p s j := by
  by_cases b : j≤20
  · simp [board,b]
  let k := (j-21).toNat/856
  let r := (j-21).toNat%856
  have e : j=↑(edge k)+1+↑r := by unfold edge k r;omega
  have a : r<856 := by unfold r;omega
  have t : r≠810 := by have g:=l k; unfold trigger at g;omega
  rw [e,slot _ _ _ _ a,slot _ _ _ _ a,record,record]
  split
  · rfl
  have h : ∀u v : Bool, ∀i : Fin 56,i.val≠45 → (key u).testBit i=(key v).testBit i := by
    decide +kernel
  exact h _ _ ⟨855-r,by omega⟩ (by dsimp only;omega)

theorem clocked (p : Program) (q : Bits) (k m : Nat)
    (a : ∀i,k≤i → p (i+m)=p i) (b : ∀i,k≤i → q (i+m)=q i)
    (j : Int) (l : ↑(edge k)<j) :
    board p q (j+856*↑m)=board p q j := by
  unfold edge at l
  rw [board,board,if_neg (by omega),if_neg (by omega)]
  dsimp only
  rw [show (j+856*↑m-21).toNat/856=(j-21).toNat/856+m by omega,
      show (j+856*↑m-21).toNat%856=(j-21).toNat%856 by omega,a _ (by omega),b _ (by omega)]

variable {p : Program} {q : Bits} {d n k : Nat}

theorem strip (h : n+edge k+800=d) :
    drop (line (board p q) d) n=
      prefixTape (p k).word (drop (line (board p q) d) (n+800)) := by
  have g : width (p k).word=800 := (shape _ _ _).2
  funext i
  by_cases l : i<800
  · rw [drop,line,show (↑d:Int)-↑(n+i:Nat)=↑(edge k)+1+↑(799-i:Nat) by omega,
      slot _ _ _ _ (by omega),record,if_pos (by omega),
      show 799-(799-i)=i by omega,Digit.raw]
    exact early _ _ _ _ (by omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 800≤i)
  rw [←g,late,drop,drop,Nat.add_assoc]

theorem plate (h : n+edge k+856=d) :
    Window (line (board p q) d) n (54+2) (key (q k)).testBit := by
  intro i l
  rw [line,show (↑d:Int)-↑(n+i:Nat)=↑(edge k)+1+↑(855-i:Nat) by omega,
    slot _ _ _ _ (by omega),record,if_neg (by omega),
    show 855-(855-i)=i by omega]

theorem start (h : n+2+edge k+856=d) (r : q k=true) :
    Running (line (board p q) d) (n+2+56) 0 true := by
  have g := plate (p:=p) (q:=q) h
  rw [r] at g
  exact ⟨rfl,⟨free_ok (Range.inside g) (by decide +kernel)⟩⟩

theorem standby (h : n+edge k+856=d) (r : q k=false) :
    drop (line (board p q) d) n=
      prefixTape Select.finish (drop (line (board p q) d) (n+56)) := by
  have u := plate (p:=p) (q:=q) h
  rw [r] at u
  funext i
  by_cases l : i<56
  · have g : ∀j : Fin 56,(key false).testBit j=prefixTape Select.finish empty j := by
      decide +kernel
    exact (u i l).trans ((g ⟨i,l⟩).trans (early _ _ _ _ l))
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 56≤i)
  rw [←show width Select.finish=56 by rfl,late,drop,drop,Nat.add_assoc]

theorem tail (h : n+20=d) : drop (line (board p q) d) n=Ripple.tail := by
  funext r
  rw [drop,line,board,if_pos (by omega),wallpaper,
      show (-((↑d:Int)-↑(n+r:Nat))%20).toNat=r%20 by omega]
  have g : ∀i : Fin 20,picture i 0=(Ripple.code true false).testBit i := by decide +kernel
  exact g ⟨r%20,by omega⟩

end Field.Machine.Finite.Beacon.Station
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
