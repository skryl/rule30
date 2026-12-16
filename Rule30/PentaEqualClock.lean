import Rule30.PentaEqualInstall
import Rule30.PentaVeilPast

/-! Keep the entire moving computation for the two-input table.
The rightmost edge of the generated command and its whole eastern
suffix recur after each displacement (2048,2048), without edits. -/
namespace Rule30.Penta.Equal.Retry
open Rotor.Front.Pair.Compass
open Queue.Flare
open Bridge (q stepSize)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 400000
variable {x y w b : Bool}

def row (x y : Bool) := Tidepool.install 165904 (data x y)
def shift := Tidepool.start 165904+36

theorem openAt : Tidepool.Opens 165904 := by unfold Tidepool.Opens;decide
theorem geometry : Tidepool.start 165904=5309139 ∧ shift=5309175 ∧
    Pin.shift 165904 6=5309131 ∧ Pin.due 165904=10784175 := by decide +kernel

theorem retained (x y : Bool) (u : Nat) (j : Int) (p : -36≤j-↑u) :
    run (row x y) u (j+shift)=run (raw x y) u j := by
  have g := Tidepool.preserved (data x y) openAt u (j+44) (by omega)
  have e := Tidepool.preserved (data x y) Equal.openAt u (j+44) (by omega)
  rw [show j+44+Pin.shift 165904 6=j+shift by unfold Pin.shift shift Tidepool.start;omega] at g
  rw [show j+44+Pin.shift 145708 6=j+Equal.shift by
    unfold Pin.shift Equal.shift Tidepool.start;omega] at e
  rw [row,g,←e]
  exact Equal.retained x y u j p

theorem shared (x y c d : Bool) (j : Int) (l : j<5309139 ∨ 5309176<j) :
    row x y j=row c d j := by
  rcases l with z|z
  · exact Tidepool.common _ _ _ _ (by rw [geometry.1];omega)
  have g : j=Tidepool.start 165904+↑(j-5309139).toNat := by rw [geometry.1];omega
  have p : 0≤(↑(j-5309139).toNat:Int) := by omega
  rw [g,row,row,Tidepool.literal _ _ _ p,Tidepool.literal _ _ _ p,
      data,data,show (↑(j-5309139).toNat:Int)-36= -36+↑(j-5309139).toNat by omega]
  exact independent x y c d _ (by omega)

theorem heads (x y : Bool) (i : Fin 3) (h : tape x y i.val≠[]) :
    run (row x y) (epoch x y i.val) (position x y i.val+shift)=(tape x y i.val).head?.getD false := by
  rw [retained]
  · exact sample x y i h
  have : dist i.val≤36 := (show ∀j : Fin 3,dist j.val≤36 by decide) i
  unfold position;omega

theorem writes (x y : Bool) (j : Fin 2) :
    run (row x y) (8*Veil.due 2 (2+j.val) 1)
      (-↑(dist (2+j.val))+↑(8*Veil.due 2 (2+j.val) 1)+shift)=key x y (2+j.val) := by
  rw [retained]
  · exact cost x y j
  have : dist (2+j.val)≤36 := (show ∀i : Fin 2,dist (2+i.val)≤36 by decide) j
  omega

theorem start (x y : Bool) (i : Int) (h : 5309148≤i) :
    run (row x y) 2048 (i+2048)=row x y i := by
  have p : -27≤i-shift := by rw [geometry.2.1];omega
  have g := Veil.Past.same q (phase x y) 2 0 (i-shift)
    (by rw [show q.tap (Veil.rank 2)= -27 from taps 2];exact p)
  rw [show Veil.Past.time q (0+Veil.period 2)=2048 from rfl,
      show Veil.Past.time q 0=0 from rfl,Int.natCast_zero,Int.add_zero,
      show (↑(2048:Nat):Int)=2048 from rfl] at g
  have a := retained x y 2048 (i-shift+2048) (by omega)
  have b := retained x y 0 (i-shift) (by omega)
  rw [show i-shift+2048+shift=i+2048 by omega] at a
  rw [run,run,Int.sub_add_cancel] at b
  have z (r : Row) : run r 0=r := rfl
  rw [z] at g
  rw [a,b,raw]
  exact g

theorem translates (x y : Bool) (t : Nat) (j : Int) (l : 5309148+↑t≤j) :
    run (row x y) (t+2048) (j+2048)=run (row x y) t j := by
  induction t generalizing j with
  | zero => exact start x y j (by omega)
  | succ t ih =>
    rw [show t+1+2048=t+2048+1 by omega]
    change Rule30.step (run (row x y) (t+2048)) (j+2048)=Rule30.step (run (row x y) t) j
    rw [Rule30.step,Rule30.step,
      show j+2048-1=j-1+2048 by omega,show j+2048+1=j+1+2048 by omega,
      ih (j-1) (by omega),ih j (by omega),ih (j+1) (by omega)]

theorem periodic (x y : Bool) (t n : Nat) (j : Int) (l : 5309148+↑t≤j) :
    run (row x y) (t+2048*n) (j+↑(2048*n:Nat))=run (row x y) t j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show t+2048*(n+1)=t+2048*n+2048 by omega,
        show j+↑(2048*(n+1):Nat)=j+↑(2048*n:Nat)+2048 by omega,
        translates _ _ _ _ (by omega),ih]

theorem issued (h : (x || y)=true) (n : Nat) :
    run (row x y) (epoch x y 2+2048*n) (position x y 2+shift+↑(2048*n:Nat))=true := by
  have j : position x y 2+shift=5309148+↑(epoch x y 2) := by
    rw [position,geometry.2.1,show dist 2=27 by decide];omega
  rw [periodic _ _ _ _ _ (by omega),retained _ _ _ _ (by
    unfold position;rw [show dist 2=27 by decide];omega),high h]

end Rule30.Penta.Equal.Retry
