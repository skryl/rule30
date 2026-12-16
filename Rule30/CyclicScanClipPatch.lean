import Rule30.CyclicScanClipDelay

/-! The finite inverse installation uses one initial western cell per tick. It reproduces the physical heads, complete append words and final stationary register of the infinite run. -/
namespace Rule30.CyclicScan.Clip
open ForwardLoom.Braid
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Packet (Has evolve agree)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

theorem finiteWest (m n k : Nat) (e : Row) :
    Pins (Shuttle.build (feed m) n e k) (tick k) (Shuttle.stock (feed m) n) := by
  induction k generalizing n with
  | zero => intro i p l;rw [tick,Nat.mul_zero] at p;omega
  | succ k ih =>
    rw [Shuttle.build,tick,Nat.mul_succ,Nat.add_comm (period*k) period]
    intro i p l
    exact ((feed m n).pins (ih (n+1)) i p l).trans ((Shuttle.installed (feed m) n i l).symm)

def patch (m : Nat) (z : Bits) (k : Nat) : Row := fun i =>
  if i< -(tick k:Int) then false
  else Twin.attach (Shuttle.build (feed m) 0 (fun _ => false) k) (store z) (fun _ => false) i

theorem bounded (m : Nat) (z : Bits) (k : Nat) (i : Int)
    (l : i< -(tick k:Int) ∨ 11≤i) : patch m z k i=false := by
  rw [patch]
  split
  · rfl
  rw [Twin.attach,if_neg (by omega),if_neg (by omega)]

theorem intactCone (m : Nat) (z : Bits) (j k t : Nat) (i : Int)
    (p : (tick j:Int)+t≤i+tick k) :
    run (visit (patch m z k) j) t i=run (visit (seed m z (fun _ => false)) j) t i := by
  rw [visit,visit,←run_add,←run_add]
  apply light_cone
  intro r l _
  rw [patch,if_neg (by omega),seed,Shuttle.seed,Twin.attach,Twin.attach]
  split
  · exact finiteWest m 0 k _ r (by omega) (by assumption)
  rfl

theorem finite (m : Nat) (z : Bits) {j k : Nat} (l : j<k) :
    let x := patch m z k
    let y := seed m z (fun _ => false)
    seen x j=seen y j ∧ appendAt x j=appendAt y j ∧
    ∀i : Int,0≤i → visit x k i=visit y k i := by
  have w : tick j+13172≤tick k := by unfold tick period;omega
  dsimp only
  refine ⟨?_,?_,fun i hi => intactCone m z k k 0 i (by omega)⟩
  · rw [seen,seen,read,read,intactCone m z j k 6 3 (by omega),
      intactCone m z j k 8 2 (by omega),intactCone m z j k 8 (-4) (by omega)]
  rw [appendAt,appendAt,written,written,word,word,intactCone m z j k 93 (-41) (by omega),
    intactCone m z j k 93 (-39) (by omega),intactCone m z j k 93 (-45) (by omega)]

end Rule30.CyclicScan.Clip
