import Rule30.LampStopMeterDispatch
import Rule30.LampStopMeterTapCompare

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 15000000

/-!
A switch can release a calculation on any independent stream of
equal-width register operations. The board depends only on the
selector fields and instruction words. Its definition never calls
the operation semantics or locates a selected slot.
-/

namespace Field.Machine.Finite.Beacon.Dispatch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

structure Job (L : Nat) where
  word : List Bool
  span : width word=L
  act : Bool → Registers
  sound (c : Bool) : Works (register c) (register (act c).data) word (act c).pulses

def idle : Job 0 := ⟨[],rfl,fun c => ⟨c,0⟩,fun c => Tap.identity c⟩

def digit (d : Station.Digit) : Job 800 :=
  ⟨d.word,(shape _ _ _).2,fun c => ⟨d.next c,d.toll c⟩,fun c => Field.execute c d.a d.b d.op⟩

variable {L M : Nat}

def join (s : Job L) (t : Job M) : Job (L+M) where
  word := s.word++t.word
  span := by rw [count,s.span,t.span]
  act c := let v := s.act c
           let z := t.act v.data
           ⟨z.data,v.pulses+z.pulses⟩
  sound c := Works.follow (s.sound c) (t.sound _)

abbrev Program (L : Nat) := Nat → Job L
abbrev Switches := Nat → Nat

def labels (p q : Bits) : Switches := fun k => tile (p k) (q k)
def edge (L k : Nat) := 20+(152+L)*k

def block (s : Job L) (w r : Nat) :=
  if r<L then prefixTape s.word empty (L-1-r)
  else w.testBit (151+L-r)

def place (f : Program L) (g : Switches) : Row := fun j =>
  if j≤20 then wallpaper j
  else
    let d := (j-21).toNat
    block (f (d/(152+L))) (g (d/(152+L))) (d%(152+L))

def board (f : Program L) (p q : Bits) := place f (labels p q)

variable {f : Program L} {g : Switches} {n k d : Nat} {p q : Bits}

theorem next (L k : Nat) : edge L (k+1)=edge L k+(152+L) := by
  rw [edge,Nat.mul_succ,←Nat.add_assoc]
  rfl

theorem index (L k r : Nat) (l : r<152+L) :
    (edge L k-20+r)/(152+L)=k ∧ (edge L k-20+r)%(152+L)=r := by
  rw [edge,Nat.add_sub_cancel_left,Nat.mul_add_div (by omega),Nat.div_eq_of_lt l,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt l]
  exact ⟨rfl,rfl⟩

theorem slot (f : Program L) (g : Switches) (k r : Nat) (l : r<152+L) :
    place f g (↑(edge L k)+1+↑r)=block (f k) (g k) r := by
  have b : 20≤edge L k := by unfold edge;omega
  rw [place,if_neg (by omega)]
  dsimp only
  rw [show ((↑(edge L k):Int)+1+↑r-21).toNat=edge L k-20+r by omega,
    (index _ _ _ l).1,(index _ _ _ l).2]

theorem selector (f : Program L) (g : Switches) (k r : Nat) (l : r<152) :
    place f g (↑(edge L (k+1))-↑r)=(g k).testBit r := by
  rw [next,show (↑(edge L k+(152+L):Nat):Int)-↑r=↑(edge L k)+1+↑(151+L-r:Nat) by omega,
      slot _ _ _ _ (by omega),block,if_neg (by omega),show 151+L-(151+L-r)=r by omega]

theorem pinsAt (f : Program L) (p q : Bits) (k : Nat) :
    board f p q (↑(edge L (k+1))-64)=p k ∧ board f p q (↑(edge L (k+1))-69)=q k := by
  rw [board,show (64:Int)=↑(64:Nat) by rfl,show (69:Int)=↑(69:Nat) by rfl,
      selector _ _ _ _ (by decide),selector _ _ _ _ (by decide)]
  exact pins _ _

theorem segment (h : n+edge L (k+1)=d) :
    Window (line (place f g) d) n 152 (g k).testBit := by
  intro i l
  rw [line,show (↑d:Int)-↑(n+i:Nat)=↑(edge L (k+1))-↑i by omega,selector _ _ _ _ l]

theorem instruction (h : n+edge L k+L=d) :
    drop (line (place f g) d) n=
      prefixTape (f k).word (drop (line (place f g) d) (n+L)) := by
  funext i
  by_cases l : i<L
  · rw [drop,line,show (↑d:Int)-↑(n+i:Nat)=↑(edge L k)+1+↑(L-1-i:Nat) by omega,
      slot _ _ _ _ (by omega),block,if_pos (by omega),show L-1-(L-1-i)=i by omega]
    exact early _ _ _ _ (by rw [Job.span];omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : L≤i)
  have a := late (f k).word (drop (line (place f g) d) (n+L)) r
  rw [Job.span] at a
  rw [a,drop,drop,Nat.add_assoc]

theorem fixed (f : Program L) (g : Switches) (s m : Nat)
    (a : ∀i,s≤i → f (i+m)=f i) (b : ∀i,s≤i → g (i+m)=g i)
    (j : Int) (l : ↑(edge L s)<j) :
    place f g (j+↑((152+L)*m:Nat))=place f g j := by
  have z : 20≤edge L s := by unfold edge;omega
  rw [place,place,if_neg (by omega),if_neg (by omega)]
  dsimp only
  have c : s≤(j-21).toNat/(152+L) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm];unfold edge at l;omega)
  rw [show (j+↑((152+L)*m:Nat)-21).toNat=(j-21).toNat+(152+L)*m by omega,
    Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left,a _ c,b _ c]

end Field.Machine.Finite.Beacon.Dispatch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
