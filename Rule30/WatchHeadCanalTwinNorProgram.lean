import Rule30.WatchHeadCanalTwinNorAlarm

import Rule30.CyclicScanTwinEdit

/-! A finite sequence of arbitrary two-bit maps. Every step uses
the two bits produced at the previous step. The western command
tape depends on the operations alone. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor
open Rule30.CyclicScan
open Twin (Station Bits Code stack)
open ForwardLoom.Braid (view view_run)
set_option Elab.async false

def tail : Row := fun i =>
  if i< -22 then ground 11 (-23-i).toNat else panel.testBit (i+22).toNat

def duration (k : Nat) := 157*k
def base (k n : Nat) := source (duration k) n+23
def start (k n : Nat) := base k n+75*↑k
def location (k n i : Nat) := start k n-75*↑i

def install (p : Code) (z : Bits) (e : Row) (k n : Nat) :=
  view (Twin.attach (stack p 0 tail k) z e) (-(start k n))

def Prepared (x : Row) (d : Int) (p : Code) (r k : Nat) (z : Bits) :=
  Station (view x d) (stack p r tail k) z

variable {x : Row} {b d : Int} {p : Code} {z : Bits} {i k n r : Nat}

theorem mounted (p : Code) (z : Bits) (e : Row) (k n : Nat) :
    Prepared (install p z e k n) (start k n) p 0 k z := by
  have a : view (install p z e k n) (start k n)=Twin.attach (stack p 0 tail k) z e := by
    funext j
    rw [install,view,view,show -start k n+(start k n+j)=j by omega]
  rw [Prepared,a];exact Twin.mounted _ _ _

theorem Prepared.follow (h : Prepared x d p r k z) (l : i≤k) :
    Prepared (run x (duration i)) (d-75*↑i) p (r+i) (k-i) (Twin.eval p r z i) := by
  induction i with
  | zero => simpa [duration,run,Twin.eval] using h
  | succ j ih =>
    have s := ih (by omega)
    rw [Prepared,show k-j=k-(j+1)+1 by omega,stack] at s
    have a := Twin.Station.step (p:=p) (n:=r+j) s
    have b : Twin.atRound (view (run x (duration j)) (d-75*↑j)) 1 =
        view (run x (duration (j+1))) (d-75*↑(j+1:Nat)) := by
      funext v
      rw [Twin.atRound,Twin.after,view_run,←run_add,view,view,view,Twin.site]
      unfold duration
      congr 1 <;> omega
    rw [b] at a
    rw [Prepared,Twin.eval,←Nat.add_assoc]
    exact a

theorem connected (h : Station (view x (b+23)) tail z) : Ready x b z := by
  refine ⟨?_,?_,?_⟩
  · intro i
    have a := h.1 (-23-↑i) (by omega)
    rw [view,tail,if_pos (by omega),show b+23+(-23-↑i)=b-↑i by omega,
      show ((-23:Int)-(-23-↑i)).toNat=i by omega] at a
    exact a
  · intro i l
    have a := h.1 (-22+↑i) (by omega)
    rw [view,tail,if_neg (by omega),show b+23+(-22+↑i)=b+1+↑i by omega,
      show ((-22:Int)+↑i+22).toNat=i by omega] at a
    exact a.symm
  intro i l
  have a := h.2 i l
  rw [view,Int.zero_add] at a
  exact a

theorem Prepared.finish (h : Prepared x (b+23+75*↑k) p r k z) :
    Ready (run x (duration k)) b (Twin.eval p r z k) := by
  have a := h.follow (i:=k) (by omega)
  rw [Prepared,Nat.sub_self,stack,show b+23+75*↑k-75*↑k=b+23 by omega] at a
  exact connected a

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor
