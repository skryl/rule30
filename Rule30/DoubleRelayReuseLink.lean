import Rule30.DoubleRelayReuse
import Rule30.DoubleRelayGuardTile

/-!
Load the two-write register west of an arbitrary guarded command.
The first sign can be consumed independently of the second write.
-/

namespace Rule30.Two.Feedback.Five.OutPort.Reuse
open Ruler Routing.Op

/-- Local coordinates place ray zero at the western end of the main digit. -/
def view (x : Row) : Row := fun i => x (i-68)
def atMain (x : Row) : Row := fun i => x (i-46)

def link (d : Digit) (q : Bool) (target : Row) : Row := fun i =>
  if i< -68 then OutPort.load d target (i+46)
  else (shape d q false).testBit (i+68).toNat

theorem linkPins (d : Digit) (q : Bool) {x y : Row} {k : Nat} (h : Pins x k y) :
    Pins (link d q x) (68+k) (link d q y) := by
  intro i lo hi
  unfold link
  split
  · exact loadPins d h _ (by omega) (by omega)
  rfl

private theorem stable (d : Digit) (q c : Bool) (i : Fin 68) :
    (shape d q false).testBit i.val=(shape d q c).testBit i.val := by
  decide +revert +kernel

private theorem backBit (d : Digit) (q c : Bool) :
    (shape d q c).testBit 68=c ∧ (shape d q c).testBit 69=true := by
  decide +revert +kernel

private theorem headBit (d : Digit) (q c : Bool) (i : Fin 22) :
    (shape d q c).testBit i.val=(word d).testBit i.val := by
  decide +revert +kernel

variable {x y : Row} {d : Digit} {q : Bool}

theorem linked (h : LeftEq x (link d q y)) (g : x 1=true) :
    Loaded (view x) d q (x 0) := by
  intro i hi
  change i<70 at hi
  change x (0+↑i-68)=(shape d q (x 0)).testBit i
  by_cases l : i<68
  · rw [h _ (by omega),link,if_neg (by omega),show (0+↑i-68+68:Int).toNat=i by omega]
    exact stable d q (x 0) ⟨i,l⟩
  rcases (show i=68 ∨ i=69 by omega) with rfl|rfl
  · exact (backBit d q (x 0)).1.symm
  exact g.trans (backBit d q (x 0)).2.symm

theorem connected (h : LeftEq x (link d q y)) (g : x 1=true) :
    LeftEq (atMain x) (OutPort.load d y) ∧ atMain x 1=true := by
  have v := linked h g
  refine ⟨?_,v.input.2.2.1⟩
  intro i hi
  by_cases l : i< -22
  · rw [atMain,h _ (by omega),link,if_pos (by omega),Int.sub_add_cancel]
  have z : Packet.Has (OutPort.load d y) (-22) 22 (word d) :=
    (ready (safe d) (OutPort.shield y)).1
  have u : (i+22).toNat<22 := by omega
  have a := (v _ (show (i+22).toNat<70 by omega)).trans
    ((headBit d q (x 0) ⟨_,u⟩).trans (z _ u))
  dsimp only [view] at a
  rw [show (0+↑(i+22).toNat-68:Int)=i-46 by omega,
    show (-22+↑(i+22).toNat:Int)=i by omega] at a
  exact a

theorem sync (x : Row) : close (atMain x)=frame (view x) 11 := by
  funext i
  unfold close atMain frame view
  rw [Recurrent.translate,Recurrent.translate]
  congr 1;omega

theorem sendEdited {w : Row} {b : Bool} (v : Written w y b)
    (u : Digit) (e : Bool) : Written (repack w u e) y (hi u) := by
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [repack,put,if_neg (by omega),put,if_neg (by omega),put,if_neg (by omega),v.base _ l]
  · intro i l
    rw [repack,put,if_neg (by omega),put,if_neg (by omega),put,if_neg (by omega),v.guard _ l]
  simp [repack,put]

def stage (x : Row) (u : Digit) (e p : Bool) :=
  put (issue (frame (view x) 11) u e) 46 p

/-- Both data bits, the eastern high and the eastern command can be
replaced independently. The two outputs still go to the correct places. -/
theorem fork (h : LeftEq x (link d q y)) (g : x 1=true) (u : Digit) (e p : Bool) :
    let z := stage x u e p
    LeftEq z y ∧ z 0=hi u ∧ z 1=true ∧ digit (frame z 27)=minus u p := by
  obtain ⟨a,b⟩ := connected h g
  have t := (write a b).2.2
  rw [sync] at t
  obtain ⟨l,s,r⟩ := (sendEdited t u e).send
  refine ⟨?_,s,r,((linked h g).control u e p).2.2.2.2⟩
  intro i hi
  rw [stage,put,if_neg (by omega)]
  exact l _ hi

theorem natural (h : LeftEq x (link d q y)) (g : x 1=true) :
    stage x (debit d q) (!(x 0)) (!(x 0))=frame (view x) 13 := by
  have a := linked h g
  have b := a.twice.2.2.2.2.2.2.1
  rw [stage,a.restore,←b,putSelf]

/-- In parallel with the second write, the first high bit debits
a bank of any chosen width. The terminal borrow is itself guarded. -/
theorem parallel {a k : Nat} (fits : a<2^k)
    (h : LeftEq x (link d q (tape (binary a k) y))) (g : x 1=true) :
    let z := frame (view x) 13
    digit (frame (view x) 40)=minus (debit d q) (!(x 0)) ∧
    opening z k=a ∧ z 0=sign d q ∧ closing z k+(z 0).toNat=a+2^k*(front z k 0).toNat ∧
    LeftEq (front z k) y ∧ front z k 0=(z 0 && decide (a=0)) ∧ front z k 1=true := by
  have t := fork h g (debit d q) (!(x 0)) (!(x 0))
  dsimp only at t
  rw [natural h g,←Ruler.add] at t
  obtain ⟨l,s,r,v⟩ := t
  have arm : Armed (frame (view x) 13) (binary a k) y := ⟨l,r⟩
  have p := subtract arm fits
  exact ⟨v,p.1,s,p.2.2,terminal arm fits⟩

end Rule30.Two.Feedback.Five.OutPort.Reuse
