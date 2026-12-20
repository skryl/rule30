import Rule30.GridRevisitPulse23Run
import Rule30.BobbinRelayRailCountStock

/-!
Actual forward Rule 30 sites for every finite bank prefix and every epoch
through the first release. Increasing the requested bank length changes only
the observation time. Every finite input has a period-372 western exterior.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

def depth (v : List Op) (j m : Nat) := cost v+port v+24*j+372*m+16
def date (v : List Op) (j m : Nat) := RingScan.date (depth v j m) (cost v+23*j)
def bell (v : List Op) (j m : Nat) := RingScan.date (depth v j m+1) (cost v+(23*j+3))

variable {v : List Op} {b : Bool} {j k m : Nat} {a : Bank.Data}

theorem order (v : List Op) (j m : Nat) :
    date v j m<bell v j m ∧ bell v j m<date v (j+1) m := by
  have h := Nat.lt_two_pow_self (n:=depth v j m)
  have z : 2^(depth v j m+1)*2≤2^depth v (j+1) m := by
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold depth;omega)
  unfold date bell RingScan.date
  rw [Nat.pow_succ] at z ⊢
  unfold depth at *;omega

theorem snapshot (v : List Op) (b : Bool) (a : Bank.Data) (m : Nat) (l : Legal v b.toNat)
    (p : j≤value v b.toNat) (r : Nat) (e : r<372*m) :
    let t := date v j m
    Rule30.run (RingScan.row (start b v a)) t (↑t-↑(port v+r : Nat))=
      Bank.store (fun i => Release.bit (a i) j) r := by
  obtain ⟨h,d⟩ := ready l a
  have u : drop (passes (start b v a) (cost v+23*j)) (port v)=
      Bank.store (fun i => Release.bit (a i) j) := by
    rw [passes_add]
    exact Bank.partialUpdate h d p
  have g := observe (start b v a) (depth v j m) (cost v+23*j) (port v+r)
    (by unfold depth;omega) (by unfold depth;omega)
  simpa only [date,atTime,Cascade.frame,Int.zero_add] using g.trans (congrFun u r)

theorem release (l : Legal v b.toNat) (a : Bank.Data) (m : Nat) (p : j≤value v b.toNat) :
    let t := bell v j m
    Rule30.run (RingScan.row (start b v a)) t (↑t-↑(port v+12 : Nat))=
      ((j==value v b.toNat) && !Release.bit (a 0) j) := by
  have g := observe (start b v a) (depth v j m+1) (cost v+(23*j+3)) (port v+12)
    (by unfold depth;omega) (by unfold depth;omega)
  simpa only [bell,atTime,Cascade.frame,Int.zero_add] using g.trans (markAt l a p)

theorem compile_period {s : Tape} {n : Nat} (h : Repeats s n 372) (v : List Op) :
    Repeats (compile v s) (width v+2*cost v+n) 372 := by
  induction v with
  | nil => simpa [compile,width,cost] using h
  | cons o v ih =>
    rw [width,cost,compile,Op.block,
      show o.width+width v+2*(o.fee.length+cost v)+n=
        o.width+(width v+2*cost v+n+2*o.fee.length) by omega]
    exact joinRepeats (filled ih _) _ _

theorem periodic (v : List Op) (b : Bool) (a : Bank.Data) (m : Nat)
    (z : ∀i,m≤i → a i=false) :
    Repeats (start b v a) (80+(width v+2*cost v+372*m)) 372 := by
  apply joinRepeats
  apply compile_period
  intro i l
  rw [Bank.store,Bank.store,z _ (by omega),z _ (by omega),Nat.add_mod_right]

end Rule30.Grid.Revisit.Pulse23
