import Rule30.CopperGuardCarrier

/-!
A five-bit time word at a fixed physical site recognizes a flag
on a moving carrier. Every tick, including each packet junction,
is covered. There is no trial selection or initialization phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
open Ruler (frame)

def report (z : Nat → Bool) :=
  !z 0 && !z 1 && z 2 && z 3 && z 4

def sample (v w : Letter) (k i : Nat) :=
  bit (if k+i<48 then v else w) ((k+i)%12) ((k+i)%48)

set_option maxHeartbeats 8000000 in
theorem windows : ∀ a b c d : Bool, ∀ k : Fin 48,
    report (sample (a,b) (c,d) k.val)=(decide (k.val=9) && a) := by
  decide +kernel

def trace (x : Row) (m : Int) (t : Nat) := fun i => run x (t+i) (48*m)

theorem taken (f : Stream) (m : Int) (t i : Nat) (l : i≤4) :
    trace (sheet f 0) m t i=
      sample (f (↑(t/48)-m)) (f (↑(t/48)-m+1)) (t%48) i := by
  rw [trace,show run (sheet f 0) (t+i) (48*m)=
      frame (sheet f 0) (t+i) (48*m-↑(t+i)) by rw [frame,Int.sub_add_cancel],
    idle,sheet,sample,show (t+i)%12=(t%48+i)%12 by omega,
    show (-(48*m-↑(t+i))%48).toNat=(t%48+i)%48 by omega]
  split <;> congr 2 <;> omega

theorem anyTick (f : Stream) (m : Int) (t : Nat) :
    report (trace (sheet f 0) m t)=true ↔ t%48=9 ∧ (f (↑(t/48)-m)).1=true := by
  let v := f (↑(t/48)-m)
  let w := f (↑(t/48)-m+1)
  have g := windows v.1 v.2 w.1 w.2 ⟨t%48,by omega⟩
  have a : report (trace (sheet f 0) m t)=report (sample v w (t%48)) := by
    unfold report
    rw [taken f m t 0 (by decide),taken f m t 1 (by decide),taken f m t 2 (by decide),
      taken f m t 3 (by decide),taken f m t 4 (by decide)]
  rw [a,g,Bool.and_eq_true,decide_eq_true_iff]

theorem zero (f : Stream) (t : Nat) :
    report (fun i => run (sheet f 0) (t+i) 0)=true ↔
      ∃ n : Nat, t=48*n+9 ∧ (f n).1=true := by
  have e := anyTick f 0 t
  rw [show trace (sheet f 0) 0 t=(fun i => run (sheet f 0) (t+i) 0) by
    funext i;simp [trace],Int.sub_zero] at e
  rw [e]
  constructor
  · exact fun h => ⟨t/48,by omega,h.2⟩
  rintro ⟨n,g,k⟩
  rw [show t/48=n by omega]
  exact ⟨by omega,k⟩

theorem data : ∀ a b : Bool, bit (a,b) 0 24=b := by
  decide +kernel

theorem payload (f : Stream) (n : Nat) :
    run (sheet f 0) (48*n+24) 0=(f n).2 := by
  let t := 48*n+24
  rw [show run (sheet f 0) (48*n+24) 0=frame (sheet f 0) t (-↑t) by
       rw [frame,show -↑t+(↑t:Int)=0 by omega],
    idle,sheet,Int.neg_neg,show t%12=0 by unfold t;omega,
    show (↑t:Int)/48=↑n by unfold t;omega,
    show ((↑t:Int)%48).toNat=24 by unfold t;omega]
  exact data _ _

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
