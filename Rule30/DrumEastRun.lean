import Rule30.DrumEastRay

/-! Finite preparations, arbitrary exterior. Wait n groups of 65
ticks before retrieving the independent eastern state. -/
namespace Rule30.DrumEast
open Packet Routing.Op
open Recurrent (frame translate toggle)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def base (n : Nat) (c : Fin 4) (tail : Row) : Row := fun i =>
  if i<0 then preload west n i else if i<524 then (cell c).testBit i.toNat else tail (i-12)

def board (n : Nat) (c : Fin 4) (tail : Row) : Row := fun i =>
  if -799-95*(n:Int)≤i then base n c tail (i+12) else tail i

def start (n : Nat) := 65*n+153
def launchSite (n : Nat) := 140-30*(n:Int)
def stop (n : Nat) := 65*n+546
def target (n : Nat) := -253-30*(n:Int)

theorem common (n : Nat) (c d : Fin 4) (tail : Row) (i : Int) (l : i<209) :
    board n c tail i=board n d tail i := by
  rw [board,board,base,base,if_pos (show i+12<524 by omega)]
  split
  · split
    · rfl
    have a (v : Fin 4) : Has (base n v tail) 0 524 (cell v) := by
      intro k u
      rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (k:Int).toNat=k by omega]
    have e (v : Fin 4) : (cell v).testBit (i+12).toNat=(cell 0).testBit (i+12).toNat :=
      (a v _ (by omega)).trans (((a v).replace (by decide) (shared v)) _ (by omega)).symm
    rw [e c,e d,if_pos (by omega)]
  rfl

theorem motion (n : Nat) (c : Fin 4) (tail : Row) (t : Nat) (i : Int)
    (lo : -787≤i-t) :
    run (board n c tail) (65*n+t) (i-12-30*(n:Int))=
      run (frame (base n c tail) (5*n)) t i := by
  have e : run (board n c tail) (65*n+t) (i-12-30*(n:Int))=
      run (fun j => base n c tail (j- -12)) (65*n+t) (i-12-30*(n:Int)) := by
    apply light_cone
    intro j a b
    rw [board,if_pos (by omega),show j- -12=j+12 by omega]
  unfold frame
  rw [e,Recurrent.translate,Recurrent.translate,← run_add]
  congr 1 <;> omega

theorem release (n : Nat) (c : Fin 4) (tail : Row) :
    Has (run (board n c tail) (start n)) (launchSite n-786) 786 (first 0) ∧
    run (board n c tail) (start n) (launchSite n)=out (state c n) ∧
    run (board n c tail) (stop n) (target n)=out (state c n) := by
  have a : LeftEq (base n c tail) (preload west n) := fun i h => if_pos h
  have d : Has (base n c tail) 0 524 (cell c) := by
    intro i l
    rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]
  obtain ⟨w,p⟩ := advance n a d
  obtain ⟨u,v,z⟩ := launch w p
  have m := (motion n c tail 153 152 (by decide)).trans v
  have k := (motion n c tail 546 (-241) (by decide)).trans z
  rw [show (152:Int)-12-30*n=launchSite n by unfold launchSite;omega] at m
  rw [show (-241:Int)-12-30*n=target n by unfold target;omega] at k
  refine ⟨?_,m,k⟩
  intro i l
  have r := motion n c tail 153 (-634+(i:Int)) (by omega)
  rw [show (-634:Int)+i-12-30*n=launchSite n-786+i by unfold launchSite;omega] at r
  exact (u i l).trans r.symm

theorem arrival (n : Nat) (c : Fin 4) (tail : Row) :
    run (board n c tail) (stop n) (target n)=
      run (board n c tail) (start n) (launchSite n) :=
  (release n c tail).2.2.trans (release n c tail).2.1.symm

theorem causal (n : Nat) (c : Fin 4) (tail : Row) (k : Nat) (l : k≤393) :
    let x := board n c tail
    run (toggle (run x (start n+k)) (launchSite n-k)) (393-k) (target n)=
      (!run x (stop n) (target n)) := by
  let y := board n (c+1) tail
  let x := board n c tail
  have a := release n c tail
  have b := release n (c+1) tail
  have f : ∀ j, launchSite n-2*(393:Nat)≤j → j<launchSite n →
      run x (start n) j=run y (start n) j := by
    intro j lo hi
    let i := (j-(launchSite n-786)).toNat
    have e : i<786 := by unfold i;omega
    have r := (a.1 i e).symm.trans (b.1 i e)
    rw [show launchSite n-786+i=j by unfold i;omega] at r
    exact r
  have q : launchSite n-(393:Nat)=target n := by unfold launchSite target;omega
  have z : start n+393=stop n := by unfold start stop;omega
  have g : run (run x (start n)) 393 (launchSite n-(393:Nat))≠
      run (run y (start n)) 393 (launchSite n-(393:Nat)) := by
    rw [q,←run_add,←run_add,z]
    unfold x y
    rw [a.2.2,b.2.2,parity,parity,odd]
    cases out c <;> cases decide (n%2=1) <;> decide
  have h := ray (n:=393) f g l
  rw [← run_add,← run_add,q,z] at h
  exact h

end Rule30.DrumEast
