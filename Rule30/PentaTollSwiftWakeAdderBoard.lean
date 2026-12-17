import Rule30.PentaTollSwiftWakeAdderMark
import Rule30.PentaTollSwiftWakeAdderUse

/-!
Return to physical sites. The two literal bits are at D+5 and D+12.
The rest of the preparation is fixed, up to a translation of this
one finite patch. The comparison path has at most two diagnostic
reversals. With both flags off it is exactly the unmodified run.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
open Carrier ZeroReturn.GrowingGate
set_option Elab.async false
set_option maxHeartbeats 2200000

def board (n : Nat) (b c : Bool) := move (input b c) (offset n)

def actual (n : Nat) (b c : Bool) (q : Check) (t : Nat) : Row :=
  fun i => path b c q t (i+↑t-↑(offset n))

theorem literal (n : Nat) (b c : Bool) (i : Int) :
    let d : Int := offset n
    board n b c i=(if i=d+3 then true else if i=d+5 then b else if i=d+12 then c
      else if i=d+17 then false else if i=d+19 then true else ether i) := by
  have e (j : Int) : (i-↑(offset n)=j)=(i=↑(offset n)+j) := by apply propext;omega
  simp only [board,move,input,e,ether,show (i-↑(offset n))%8=i%8 by unfold offset;omega]

theorem original (n : Nat) (b c : Bool) (q : Check) (l : q.first=false) (v : q.second=false) :
    actual n b c q=run (board n b c) := by
  funext t i
  rw [actual,plain b c q l v,board,shift,ray,show i+↑t-↑(offset n)-↑t=i-↑(offset n) by omega]

theorem installed (n : Nat) (b c : Bool) (q : Check) : actual n b c q 0=board n b c := by
  funext i
  simp [board,move,actual,path]

theorem comparison (n : Nat) (b c : Bool) (q : Check) (t : Nat) (i : Int) :
    let x := actual n b c q
    x (t+1) i=(step (x t) i ^^ (decide (i=↑(offset n)+114-↑(t+1:Nat)) && q.change (t+1))) := by
  dsimp only [actual,step]
  rw [once,show i+↑(t+1:Nat)-↑(offset n)-2=i-1+↑t-↑(offset n) by omega,
    show i+↑(t+1:Nat)-↑(offset n)-1=i+↑t-↑(offset n) by omega,
    show decide (i+↑(t+1:Nat)-↑(offset n)=114)=decide (i=↑(offset n)+114-↑(t+1:Nat)) by apply Bool.eq_iff_iff.mpr;simp;omega,
    show i+↑(t+1:Nat)-↑(offset n)=i+1+↑t-↑(offset n) by omega]

theorem markerEq (n : Nat) (b c : Bool) (q : Check) {t : Nat} (l : t≤date n+2) :
    tag (actual n b c q t) (-35)=tag (ray (input b c) t) (↑t-↑(offset n)-35) := by
  apply same
  intro k
  rw [actual,west b c q t _ (by unfold date offset at *;omega),
    show -35+↑k.val+↑t-↑(offset n)=↑t-↑(offset n)-35+↑k.val by omega]

def Armed (x : Nat → Row) (t : Nat) :=
  (∀ s,s<t → dormant (tag (x s) (-35))) ∧
  tag (x t) (-35)=110 ∧ tag (x (t+1)) (-35)=73 ∧ tag (x (t+2)) (-35)=127

theorem armed (n : Nat) (b c : Bool) (q : Check) : Armed (actual n b c q) (date n) := by
  obtain ⟨a,v,w,z⟩ := marker n b c
  refine ⟨fun t l => ?_,?_,?_,?_⟩
  · rw [markerEq _ _ _ _ (by omega)];exact a t l
  · rw [markerEq _ _ _ _ (by omega)];exact v
  · rw [markerEq _ _ _ _ (by omega)];exact w
  rw [markerEq _ _ _ _ (by omega)];exact z

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
