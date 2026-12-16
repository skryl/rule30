import Rule30.DrumPitchLogicNine
import Rule30.DrumPitchLogicReturn
import Rule30.PentaCordBoard

/-! A fixed nine-way controller with one front input. Its physical
rear bit passes through the entire 54-block program on each visit. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
open DrumMirror.Rail (Held)
open Rotor.Front.Pulse (eventuallyRepeats)
open Penta
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

abbrev Plan := Nat → Card
def script (p : Plan) : Supply.Script := fun j => slot (p j)
def seed (p : Plan) : Row := fun i =>
  if i<5 then film (Supply.base (script p)) i else false

def Stored (p : Plan) (j : Nat) (x : Row) (q : Bool) :=
  ∀m,Held x (Supply.tape (script p) j m) 20 (entry (mk false q))

def Armed (p : Plan) (j : Nat) (x : Row) (q : Bool) :=
  ∀m,Ready x (Supply.tape (script p) (j+1) m) (p j) (mk false q)

variable {p : Plan} {j : Nat} {x : Row} {q : Bool}

theorem positive (p : Plan) (j : Nat) : 0<(script p j).length := by
  rw [script,cost]; omega

theorem Stored.arm (h : Stored p j x q) : Armed p j (film x) q :=
  fun m => enter (c:=p j) (h (m+1))

theorem bootFrom (p : Plan) (x : Row) (h : ∀i,i<5 → x i=seed p i) :
    Armed p 0 x false := by
  intro m
  have b := Supply.prepared _ (positive p) (m+1)
  change Held _ (slot (p 0) ++ Supply.tape (script p) 1 m) 20 (entry 0) at b
  rw [slot,List.append_assoc,(gates 0).1] at b
  have v := openGate (u:=0) b
  exact Door.free v.1 v.2 (y:=x) (by intro i l; rw [h i l,seed,if_pos l])

theorem boot (p : Plan) : Armed p 0 (seed p) false := bootFrom p _ (fun _ _ => rfl)

theorem Armed.pins (h : Armed p j x q) : x (-1)=false ∧ x 2=q := by
  have a := Door.pins (h 0)
  rw [(by decide : ∀s,front (mk false s)=false) q,(by decide : ∀s,rear (mk false s)=s) q] at a
  exact a

theorem Armed.accept (h : Armed p j x q) (b : Bool) (m : Nat) :
    Ready (Cord.set x b) (Supply.tape (script p) (j+1) m) (p j) (mk b q) := by
  have eq : Cord.set x b=patch x (mk b q) := by
    funext i
    rw [Cord.set,patch,EdgeTrain.put,EdgeTrain.put,
      (by decide : ∀b r,front (mk b r)=b) b q,(by decide : ∀b r,rear (mk b r)=r) b q]
    by_cases l : i=2
    · subst i; rw [if_neg (by decide : (2:Int)≠ -1),if_pos rfl,h.pins.2]
    rw [if_neg l]
  rw [eq]
  exact Door.write (h m) _

theorem Armed.store (h : Armed p j x q) (b : Bool) :
    Stored p (j+1) (stepBy (release (Cord.set x b)) 53) (xor q (b && (p j).toggle)) := by
  intro m
  have a := (runSlot (h.accept b m)).1
  rw [result,(by decide : ∀b q,rear (mk b q)=q),(by decide : ∀b q,front (mk b q)=b)] at a
  exact a

theorem Armed.next (h : Armed p j x q) (b : Bool) :
    Armed p (j+1) (Tern.frame (Cord.set x b) 54) (xor q (b && (p j).toggle)) := by
  have a := (h.store b).arm
  rw [aligned] at a
  exact a

theorem Armed.idle (h : Armed p j x q) : Cord.set x false=x := by
  funext i
  by_cases a : i= -1
  · subst i; exact h.pins.1.symm
  exact Cord.replace _ _ _ a

theorem blank (p : Plan) (i : Int) (h : 5≤i) : seed p i=false := if_neg (by omega)

theorem resting (p : Plan) (j : Nat) :
    Armed p j (Tern.frame (seed p) (54*j)) false := by
  induction j with
  | zero => rw [Nat.mul_zero,zero]; exact boot p
  | succ j ih =>
    have b := ih.next false
    rw [ih.idle] at b
    rw [Nat.mul_succ,compose]
    exact b

theorem previous (p : Plan) (j : Nat) (l : 0<j) :
    Stored p j (station (seed p) (54*j)) false := by
  cases j with
  | zero => omega
  | succ j =>
    have b := resting p j
    have z := b.store false
    rw [b.idle] at z
    rw [Nat.mul_succ,Supply.advance _ _ _ (by decide)]
    exact z

theorem periodic (p : Plan) (d : Nat) (hd : 0<d) (cycle : ∀j,p (j+d)=p j) :
    eventuallyRepeats (seed p) := by
  apply Supply.periodic (script p) _ 54 d (by decide) hd
  · intro j; rw [script,script,cycle]
  intro j l i hi
  exact (previous p j l (-i).toNat).tape i
    (by have z := Supply.enough _ (positive p) j (-i).toNat; omega) hi

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
