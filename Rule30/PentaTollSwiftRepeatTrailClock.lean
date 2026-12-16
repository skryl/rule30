import Rule30.PentaTollSwiftRepeatTrailData
import Rule30.PentaTollSwiftBootWatch

/-! The 760 identical shielded commands give a fixed western
block at tick 247. Its last two commands also provide a high
at every phase of an ordinary 13-tick clock cycle. -/
namespace Rule30.Penta.Toll.Swift.Trail
open Rule30.Two.Feedback.Control
open Packet Routing.Op
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def buffer (d : Nat) (y : Row) := Dense.load (List.replicate d 140453) y
def installed := row (-9500) block
def pad (x : Row) := ∃ y,LeftEq x (buffer 760 y)

theorem padding (y : Row) : Gate.tail y=buffer 760 y := by
  have p : Gate.pad.tape=List.replicate 760 140453 := by decide +kernel
  rw [Gate.tail,p];rfl

theorem covered : (Dense.cmd 140453).Safe :=
  Dense.shielded (by decide +kernel)

theorem inlet : (Dense.cmd 140453).Present installed := by
  have z : ∀i : Fin 19,(140453:Nat).testBit i.val=block.testBit (9481+i.val) := by decide +kernel
  intro i l
  change i<19 at l
  change Nat.testBit 140453 i=_
  rw [z ⟨i,l⟩,installed,row]
  congr 1
  change 9481+i=((-19:Int)+i- -9500).toNat
  omega

theorem repeats : Pins ((Dense.cmd 140453).turn installed) 9481 installed := by
  have g := ((word (-9500) block 9507).after (m:=9481) 13 (by decide)).replace
    (m:=9481) (b:=block >>> 19) (by decide) (by decide +kernel)
  intro i l u
  have e := (g (i+9481).toNat (by omega)).symm
  rw [Nat.testBit_shiftRight,show (-9500:Int)+↑(13:Nat)+↑(i+9481).toNat=i+13-19 by omega] at e
  change run installed 13 (i+13-19)=installed i
  rw [installed,e,row]
  congr 1
  omega

theorem packed (y : Row) (d : Nat) (l : d≤500) :
    Pins (buffer d y) (19*d) installed := by
  induction d with
  | zero => intro i lo hi;omega
  | succ d ih =>
    rw [buffer,List.replicate_succ,Dense.load,show 19*(d+1)=19+19*d by omega]
    have g := ready covered (buffer d y)
    apply recover (n:=19*d) covered g.1 inlet
    intro i lo hi
    rw [g.2 _ hi,ih (by omega) i lo hi,repeats i (by omega) hi]

variable {x y : Row} {d : Nat}

theorem cut (h : LeftEq x (buffer d y)) (k : Nat) (b : k≤d) (l : k≤500) :
    Pins x (19*k) installed := by
  let z := buffer (d-k) y
  have e : buffer d y=buffer k z := by
    rw [buffer,show d=k+(d-k) by omega,←List.replicate_append_replicate,
        Rule30.Two.Feedback.Five.Device.tape_append]
    rfl
  intro i a u
  rw [h i u,e,packed z k l i a u]

theorem face (h : pad x) : Has x (-9500) 9500 block := by
  obtain ⟨y,h⟩ := h
  intro i l
  rw [cut h 500 (by decide) (by decide) _ (by omega) (by omega)]
  exact word _ _ _ i l

theorem advance (h : LeftEq x (buffer d y)) (k : Nat) (l : k≤d) :
    LeftEq (Recurrent.frame x k) (buffer (d-k) y) := by
  induction k generalizing d x with
  | zero => rwa [Recurrent.frame_zero,Nat.sub_zero]
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [buffer,List.replicate_succ,Dense.load] at h
      have r := (readied covered h).2
      rw [Nat.add_comm,Recurrent.frame_add,show d+1-(1+k)=d-k by omega]
      apply ih _ (by omega)
      intro i u
      rw [Recurrent.frame,show i-6*↑(1:Nat)=i+13-19 by omega]
      exact r i u

def shift (r : Nat) := [0,2,0,3,1,0,0,3,1,0,1,0,1][r]!
def clock (r : Nat) : Int := -38+↑r+↑(shift r)

theorem high (h : LeftEq x (buffer d y)) (l : 2≤d) (r : Nat) (b : r<13) :
    -38≤clock r ∧ clock r<0 ∧ run x r (clock r)=true := by
  have v : Has x (-38) 38 (block >>> 9462) := by
    intro i u
    rw [cut h 2 l (by decide) _ (by omega) (by omega),Nat.testBit_shiftRight,installed,row]
    congr 1;omega
  have a : ∀q : Fin 13,shift q≤3 ∧
      (evolve (block >>> 9462) q).testBit (shift q)=true := by decide +kernel
  have q : shift r≤3 ∧ (evolve (block >>> 9462) r).testBit (shift r)=true := a ⟨r,b⟩
  unfold clock
  exact ⟨by omega,by omega,((v.after (m:=4) r (by omega)) _ (by omega)).symm.trans q.2⟩

end Rule30.Penta.Toll.Swift.Trail
