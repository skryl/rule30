import Rule30.DrumEastRun
import Rule30.PentaTernIsolation

/-! At each checkpoint the front remains phase one with a low pin.
The two eastern probes distinguish all four independently selectable
wake states. After any multiple of three waits the delivery site is
exactly a Tern pin. -/
namespace Rule30.DrumEast
open Packet Routing.Op Recurrent
open Penta
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem read : ∀ c, (cell c).testBit 221=(!out c) ∧
    (cell c).testBit 518=(!c.val.testBit 1) ∧ (cell c).testBit 521=out c :=
  by decide +kernel

theorem preload_add (y : Row) (k d : Nat) :
    preload y (k+d)=preload (preload y d) k := by
  induction k with
  | zero => rw [Nat.zero_add];rfl
  | succ k ih => rw [Nat.succ_add,preload,ih,preload]

theorem checkpoint (n : Nat) (c : Fin 4) (tail : Row) (k : Nat) (l : k≤n) :
    Has (run (board n c tail) (65*k)) (-12-30*(k:Int)) 524 (cell (state c k)) := by
  have a : LeftEq (base n c tail) (preload (preload west (n-k)) k) := by
    rw [← preload_add,Nat.add_sub_of_le l]
    exact fun i h => if_pos h
  have d : Has (base n c tail) 0 524 (cell c) := by
    intro i h
    rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]
  have g := (advance k a d).2
  intro i h
  refine (g i h).trans ?_
  rw [Recurrent.frame,show 13*(5*k)=65*k by omega]
  have eq := light_cone (x:=board n c tail) (y:=fun j => base n c tail (j- -12))
    (t:=65*k) (i:= -12-30*(k:Int)+i) (fun j lo hi => by
      rw [board,if_pos (by omega),show j+12=j- -12 by omega])
  rw [eq,translate]
  congr 1
  omega

theorem probes (n : Nat) (c : Fin 4) (tail : Row) (k : Nat) (l : k≤n) :
    let x := run (board n c tail) (65*k)
    let s := state c k
    Has x (-12-30*(k:Int)) 20 (1097+238*4096) ∧
    x (209-30*(k:Int))=(!out s) ∧ x (506-30*(k:Int))=(!s.val.testBit 1) ∧
    x (509-30*(k:Int))=out s := by
  have z := checkpoint n c tail k l
  have e (i : Nat) (h : i<524) : run (board n c tail) (65*k) (i-12-30*(k:Int))=
      (cell (state c k)).testBit i := by
    rw [show (i:Int)-12-30*k= -12-30*k+i by omega]
    exact (z i h).symm
  exact ⟨z.replace (by decide) (display _),(e 221 (by decide)).trans (read _).1,
    (e 518 (by decide)).trans (read _).2.1,(e 521 (by decide)).trans (read _).2.2⟩

theorem pin (r : Nat) (c : Fin 4) (tail : Row) :
    Tern.pin (board (3*r) c tail) (5*r+14)=xor (out c) (decide ((3*r)%2=1)) := by
  rw [Tern.pin,Tern.frame,show 39*(5*r+14)=stop (3*r) by unfold stop;omega,
    show (-1:Int)-18*↑(5*r+14:Nat)=target (3*r) by unfold target;omega,
    (release (3*r) c tail).2.2,parity]

end Rule30.DrumEast
