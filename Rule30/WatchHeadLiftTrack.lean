import Rule30.WatchHeadLiftRail

/-!
A single loaded command. On its left the virgin 30-cell bands form a
fixed background of spatial period 450. Band i starts at cut i. The
incoming pair of band i+1 is the outgoing pair at cut i.
-/
namespace Rule30.HeadLift
open Packet Plan.Packed Ruler
open HeadFuse (Pair)

def cut (i : Nat) : Int := -57-30*(i:Int)
def state (i : Nat) := 2+14*i

def medium (j : Int) : Bool :=
  (belt (((j+57)/30+2)%15).toNat).testBit ((j+57)%30).toNat

def input (b : Pair) : Row :=
  fun j => if j<cut 0 then medium j else HeadFuse.source [b] j

theorem cutStep (i : Nat) : cut (i+1)+30=cut i := by unfold cut;omega

theorem stateStep (i : Nat) : state (i+1)+1=state i+15 := by unfold state;omega

theorem beatPeriod (s : Nat) : beat (s+15)=beat s := by
  unfold beat; rw [show (s+15)%15=s%15 by omega]
theorem drivePeriod (s : Nat) : drive (s+15)=drive s := by
  unfold drive; rw [show (s+15)%15=s%15 by omega]
theorem beltPeriod (s : Nat) : belt (s+15)=belt s := by
  unfold belt; rw [show (s+15)%15=s%15 by omega]

theorem railStep (x : Row) (j : Int) (i t : Nat) :
    Rail x j (state (i+1)+1+t) ↔ Rail x j (state i+t) := by
  rw [stateStep,show state i+15+t=state i+t+15 by omega]
  simp only [Rail,beatPeriod,drivePeriod]

theorem quietStep (x : Row) (i t : Nat) :
    Quiet x (cut (i+1)+30) (state (i+1)+1) t ↔ Quiet x (cut i) (state i) t := by
  simp only [Quiet,railStep,cutStep]

theorem laidBelt (b : Pair) (i : Nat) :
    Has (input b) (cut (i+1)) 30 (belt (state (i+1))) := by
  intro k l
  rw [input,if_pos (by unfold cut;omega),medium,
    show ((cut (i+1)+↑k+57)%30).toNat=k by unfold cut;omega]
  congr 1
  unfold belt state cut
  congr 1
  omega

def patch (b : Pair) := HeadFuse.seed b >>> 166

theorem sourceUpper (b : Pair) (t : Nat) (j : Int) (l : cut 0≤j) :
    frame (input b) t j=frame (HeadFuse.source [b]) t j :=
  same (a:=cut 0) (fun k a => by rw [input,if_neg (by omega)]) t j l

theorem firstBlock (b : Pair) : Has (input b) (cut 0) 244 (patch b) := by
  have e := HeadFuse.cone (HeadFuse.load (HeadFuse.tape [b])) 0
  change Has (HeadFuse.source [b]) (HeadFuse.base 0) 410 (HeadFuse.seed b) at e
  intro k l
  rw [patch,Nat.testBit_shiftRight,e _ (by omega),input,if_neg (by omega),
    show HeadFuse.base 0+↑(166+k:Nat)=cut 0+↑k by unfold HeadFuse.base cut;omega]

theorem installed (b : Pair) (i : Nat) :
    Laid (input b) (cut (i+2)) (state (i+2)) := by
  have a := laidBelt b i
  rw [←cutStep (i+1)] at a
  unfold Laid line
  rw [stateStep (i+1),beltPeriod]
  exact fun k l => (laidBelt b (i+1)).append a k (by omega)

theorem intact (b : Pair) (i t : Nat) (q : Quiet (input b) (cut i) (state i) t) :
    Has (frame (input b) t) (cut (i+1)) 30 (belt (state (i+1)+t)) := by
  induction t with
  | zero => rw [origin,Nat.add_zero];exact laidBelt b i
  | succ t ih =>
    have a := (quietStep _ _ _).mpr q t (by omega)
    rw [show state (i+1)+1+t=state (i+1)+t+1 by omega] at a
    rw [add,←Nat.add_assoc]
    exact boundary (ih (fun k l => q k (by omega))) a

theorem regular (b : Pair) (h : b.high=false) (t : Nat) :
    Rail (frame (input b) t) (cut 0) (state 0+t) := by
  let p := HeadFuse.load (HeadFuse.tape [b])
  have eq : ∀ i,(p i).high=false := by
    intro i
    by_cases a : i<0
    · exact HeadFuse.lower _ _ a
    by_cases e : i=0
    · rw [e];exact h
    unfold p
    rw [HeadFuse.load,if_neg a,HeadFuse.last _ _ (by simp;omega)]
    rfl
  have ret := HeadFuse.returns p eq
  have small (j : Int) (l : cut 0≤j) :
      frame (input b) t j=frame (input b) (t%15) j := by
    rw [sourceUpper _ _ _ l,sourceUpper _ _ _ l]
    simpa only [Nat.div_add_mod] using
      HeadFuse.stretch (x:=HeadFuse.row p) (j:=cut 0) (m:=15)
        (fun k _ => congrFun ret k) (t/15) (t%15) j l
  have ok : ∀ d u : Bool,∀ k : Fin 15,
      (⟨d,u⟩ : Pair).high=false →
      let v := evolve (patch ⟨d,u⟩) k.val
      v.testBit 0=beat (state 0+k.val) ∧
      (v.testBit 0 || v.testBit 1)=drive (state 0+k.val) := by decide +kernel
  have c := ok b.d b.u ⟨t%15,by omega⟩ h
  dsimp only at c
  have m := Quad.Glider.after (firstBlock b) (t%15) (m:=2) (by omega)
  rw [m 0 (by decide),m 1 (by decide)] at c
  rw [Rail,small _ (by omega),small _ (by omega)]
  simpa only [Int.natCast_zero,Int.add_zero,Int.natCast_one,beat,drive,
    show (state 0+t%15)%15=(state 0+t)%15 by omega] using c

theorem inactive (b : Pair) (h : b.high=false) (i t : Nat) :
    Quiet (input b) (cut i) (state i) t := by
  induction i with
  | zero => exact fun r _ => regular b h r
  | succ i ih =>
    intro r l
    have m := intact b i r (fun k g => ih k (by omega))
    simpa only [origin,Nat.add_zero] using guard m 0 (by decide)

theorem computed (b : Pair) :
    frame (input b) 2 (-15)=((!b.u) || b.d) ∧
    frame (input b) 15 (-15)=(!b.high) := by
  rw [sourceUpper _ _ _ (by decide),sourceUpper _ _ _ (by decide)]
  exact ⟨HeadFuse.gate (HeadFuse.load (HeadFuse.tape [b])) 0,
    (HeadFuse.stored (HeadFuse.load (HeadFuse.tape [b])) 0).2⟩

end Rule30.HeadLift
