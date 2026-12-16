import Rule30.ForwardLoomB75MeterPin

namespace Rule30.ForwardLoom.B75.Meter
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Rule30.HiddenTile.Holly.Home (loadSame batchSame)
open Rule30.Recurrent (frame_zero)
open Rule30.HiddenTile.Holly.Home.Nine (send outgoing)

def spins (k : Nat) : Code := List.replicate k 0
def rotated (k : Nat) (i : Phase) : Phase := ⟨(i.val+k)%9,Nat.mod_lt _ (by decide)⟩

theorem spinCost (k : Nat) : cost (spins k)=k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show spins (k+1)=0::spins k by rw [spins,spins,List.replicate_succ],cost,ih]
    exact Nat.add_comm 1 k

theorem spinApply (k : Nat) (i : Phase) : apply (spins k) i=rotated k i := by
  induction k generalizing i with
  | zero =>
    apply Fin.ext
    change i.val=(i.val+0)%9
    rw [Nat.add_zero,Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [show spins (k+1)=0::spins k by rw [spins,spins,List.replicate_succ],apply,ih]
    apply Fin.ext
    dsimp only [rotated]
    have e : ∀i : Phase,(act 0 i).val=(i.val+1)%9 := by decide +kernel
    rw [e,Nat.mod_add_mod,show i.val+1+k=i.val+(k+1) by omega]

def payload (k : Nat) (y : Row) := issue false (1031+6*k) (load (spins k) y)
def first (y : Row) := feed (payload 0 y)
def last (y : Row) := load (spins 5) (payload 1291 y)

variable {x y : Row} {i : Phase} {k : Nat} {j : Int}

theorem flight (g : Held (frame x 5) (payload k y) i) :
    Held (run x (12287+73*k)) y (rotated k (arrive i)) := by
  have a : Flight false (frame x 5) (1031+6*k) i (load (spins k) y) :=
    ⟨by omega,g⟩
  have b := Held.step (a:=spins k) (y:=y) a.read
  have e : frame (view (run (frame x 5) (1847+10*(1031+6*k)+13*(landing false).length))
      (↑(1031+6*k:Nat)-971-6*↑(landing false).length)) k=run x (12287+73*k) := by
    have q : frame x 5=view (run x 65) (-30) := by
      funext j
      rw [frame,view]
      congr 1 <;> omega
    funext j
    rw [q,frame,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view]
    have h : (landing false).length=5 := rfl
    congr 1 <;> omega
  rw [spinCost,spinApply,e] at b
  exact b

theorem firstHeld (g : Held x (first y) i) (pulse : Bool) :
    Held (run (setPin x pulse) 12287) y (arrive (image pulse i)) := by
  have a := flight (y:=y) (k:=0) (enters (y:=payload 0 y) g pulse)
  rw [←spinApply] at a
  exact a

theorem lastHeld (g : Held x (last y) i) :
    Held (run x 106530) y (rotated 1291 (effect (opcode 5) i)) :=
  flight (k:=1291) (x:=x) (y:=y) (i:=apply (spins 5) i)
    (Held.step (a:=spins 5) (y:=payload 1291 y) g)

theorem payloadSame (k : Nat) (l : j<0)
    (h : ∀t : Int,j+12192+73*↑k≤t → t<0 → x t=y t) :
    payload k x j=payload k y j := by
  rw [payload,payload,issue,issue,Launch,Launch]
  apply batchSame send outgoing l
  intro w p _
  change j+19*↑(19:Nat)≤w at p
  rw [Home.cold,Home.cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t a _
    rw [view,view]
    apply Home.Nine.armSame
    intro u c d
    apply batchSame (landing false) (landing.safe _) d
    intro v e g
    apply loadSame (spins k) g
    intro r b z
    rw [spinCost] at b
    have f : (landing false).length=5 := rfl
    exact h _ (by omega) z
  rfl

theorem firstSame (l : j<0)
    (h : ∀t : Int,j+12287≤t → t<0 → x t=y t) :
    first x j=first y j := by
  apply batchSame _ (commandsGuard false) l
  intro u e a
  change j+19*↑(5:Nat)≤u at e
  apply payloadSame 0 a
  intro r t z
  exact h _ (by omega) z

theorem lastSame (l : j<0)
    (h : ∀t : Int,j+106530≤t → t<0 → x t=y t) :
    last x j=last y j := by
  apply loadSame (spins 5) l
  intro u e a
  rw [spinCost] at e
  apply payloadSame 1291 a
  intro r t z
  exact h _ (by omega) z

end Rule30.ForwardLoom.B75.Meter
