import Rule30.CyclicScanShuttleChange

/-! A finite replay can stop the inverse installation after exactly k visits. It needs one preparatory western cell per tick and the eleven-cell station. All displayed symbols and the final station are unchanged. -/
namespace Rule30.CyclicScan.Shuttle.Queue
open ForwardLoom.Braid
open Twin (Bits Update)
open Routing.Op (LeftEq)
open CTS
set_option Elab.async false

theorem exactStock (v : List Bool) (n k : Nat) (e : Row) :
    Routing.Op.Pins (build (feed v) n e k) (tick k) (stock (feed v) n) := by
  induction k generalizing n with
  | zero => intro i p l;rw [tick,Nat.mul_zero] at p;omega
  | succ k ih =>
    rw [build,tick,Nat.mul_succ,Nat.add_comm (Dual.period*k) Dual.period]
    intro i p l
    exact ((feed v n).pins (ih (n+1)) i p l).trans ((installed (feed v) n i l).symm)

def patch (v : List Bool) (z : Bits) (k : Nat) : Row := fun i =>
  if i< -(tick k:Int) then false
  else Twin.attach (build (feed v) 0 (fun _ => false) k) z (fun _ => false) i

theorem bounded (v : List Bool) (z : Bits) (k : Nat) (i : Int)
    (l : i< -(tick k:Int) ∨ 11≤i) : patch v z k i=false := by
  rw [patch]
  split
  · rfl
  rw [Twin.attach,if_neg (by omega),if_neg (by omega)]

theorem front (v : List Bool) (z : Bits) (k t : Nat) (i : Int)
    (p : (t:Int)≤i+tick k) :
    run (patch v z k) t i=run (seed v z (fun _ => false)) t i := by
  apply light_cone
  intro j l _
  rw [patch,if_neg (by omega),seed,Shuttle.seed,Twin.attach,Twin.attach]
  split
  · exact exactStock v 0 k _ j (by omega) (by assumption)
  rfl

theorem limited (v : List Bool) (z : Bits) {j k : Nat} (l : j<k) :
    let x := patch v z k
    let y := seed v z (fun _ => false)
    seen x j=seen y j ∧ sent x j=sent y j ∧
    ∀i : Int,0≤i → visit x k i=visit y k i := by
  have w : tick j+13065≤tick k := by unfold tick Dual.period;omega
  dsimp only
  refine ⟨?_,?_,fun i hi => front _ _ _ _ _ (by omega)⟩
  · rw [seen,seen,read,read,front v z k _ (-63) (by omega),
      front v z k _ (-66) (by omega),front v z k _ (-65) (by omega)]
  rw [sent,sent,emit,emit,front v z k _ (-73) (by omega),
    front v z k _ (-72) (by omega),front v z k _ (-71) (by omega)]

end Rule30.CyclicScan.Shuttle.Queue
