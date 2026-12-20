import Rule30.LampStopBankDualStore

/-!
If both continuations consult the same counter, the second
array may be deleted. The installer needs just a bitmap of that
counter. It does not compute its parity, the intermediate value,
the other register, or the branch.
-/
namespace Rule30.LampStop.Bank.Dual.Single
open TrackSpool
open TrackSpool.Duo.Twins
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 2300000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))
  {u : Twin.Bank} {x : Row}

def OnAxis (q : Fin n) := ∀b,Pair.same p q b=true
def Fit (u : Twin.Bank) :=
  let d := Twin.axis (p s.pc)
  Twin.size d u=2^Twin.value s d

variable (a : Fit p s u)
include a

theorem first :
    scan zero (front (Twin.axis (p s.pc)) (keep p s.pc) u)=
      ⟨tested p s,keep p s.pc && decide (Twin.value s (Twin.axis (p s.pc))-1=0)⟩ := by
  dsimp only [Fit] at a
  rw [equivalent,zero,Pair.sifted,Twin.parity,Twin.size_halve,a,if_pos rfl]
  simp only [Bool.false_xor,Bool.false_eq_true,↓reduceIte,Twin.firstPower,Twin.parityPower]
  rfl

variable (e : Ready p s.pc u [] x)
include e

theorem population :
    (tape x (2*u.length+1) u.length).count true=2^(Twin.value s (Twin.axis (p s.pc))-1) := by
  dsimp only [Fit] at a
  change (tape x (count u []) u.length).count true=_
  rw [display p s.pc e,size,a,Twin.firstPower]

theorem exists_mark : ∃j,j<u.length ∧ raw x (2*u.length+1) j=true :=
  find _ _ _ _ (population p s a e)

theorem store (j : Nat) (r : j<u.length) (lit : raw x (2*u.length+1) j=true)
    (k : tested p s=false) :
    let m := 2*u.length+1
    let b := Pair.stored x (2*u.length) 0
    b=(keep p s.pc && decide (Twin.value s (Twin.axis (p s.pc))-1=0)) ∧
    altered x m j (High.tick (2*u.length)) (High.site m 1)=(!b) := by
  let g := front (Twin.axis (p s.pc)) (keep p s.pc) u
  let w := tail p s.pc []
  have d : ∀i<cut (g++w).length,x i=Bank.board zero (g++w) (Pair.stop p s.pc) i := by
    change ∀i<cut (slots p s.pc u []).length,x i=board p s.pc u [] i
    rw [width];exact e
  have val := first p s a
  have low : (scan zero g).lo=false := by dsimp only [g];rw [val];exact k
  have r0 := (High.gate zero g w (Pair.stop p s.pc) d low).1
  rw [show (g++w).length=2*u.length+1 from width p s.pc u [],
    show g.length=2*u.length from length _ _ _,show w.length=1 from rfl] at r0
  have change := (impact p s e j r lit).2.1 low
  exact ⟨r0.trans (congrArg Quad.Q.hi val),change.trans (congrArg Bool.not r0.symm)⟩

variable (h : OnAxis p s.pc) (l : ¬Two.stopped p s)
include h l

omit e in
theorem outcome :
    scan zero (slots p s.pc u [])=Pair.pairValue p s := by
  rw [slots,join,first p s a,tail,scan,keep]
  have adj := Pair.adjust (Pair.down p s.pc) (Pair.same p s.pc)
    (Twin.value s (Twin.axis (p s.pc)))
  dsimp only at adj
  rw [show tested p s=decide (Twin.value s (Twin.axis (p s.pc))=0) from rfl,adj]
  have g := Pair.updated p s l
  dsimp only at g
  rw [if_pos (h _)] at g
  change Quad.Q.mk (tested p s)
    (Pair.down p s.pc && Pair.same p s.pc (tested p s) &&
      decide (Twin.value s (Twin.axis (p s.pc))-1=0))=_
  rw [h,Bool.and_true,g];rfl

theorem result :
    let m := 2*u.length+1
    Pair.read x m=Pair.pairValue p s ∧
    Pair.after p s.pc (Pair.read x m)=(Two.step p (Two.step p s)).pc ∧
    (∀t,detector.fires (run x t) ↔
      t=date m ∧ Two.stopped p (Two.step p (Two.step p s))) := by
  have f := openFires (x:=x) zero (slots p s.pc u []) (Pair.stop p s.pc)
    (by rw [width];exact e)
  have k := openRead (x:=x) zero (slots p s.pc u []) [] (Pair.stop p s.pc)
    (by rw [List.append_nil,width];exact e)
  rw [List.append_nil,List.length_nil,width,outcome p s a h l] at k
  refine ⟨k,?_,?_⟩
  · change Pair.after p s.pc (pair x (count u []) (count u []) 0)=_
    rw [k,Pair.destination]
  intro t
  rw [f,width,outcome p s a h l,Pair.halted]
  rfl

theorem cause (j : Nat) (r : j<u.length) (lit : raw x (2*u.length+1) j=true) :
    let m := 2*u.length+1
    let y := altered x m j
    (∀i,y (tick (2*j)) i≠run x (tick (2*j)) i ↔ i=site m (m-(2*j+1))) ∧
    Pair.read x m=Pair.pairValue p s ∧
    observed y m m 0=Pair.changed (Pair.pairValue p s) ∧
    (∀t,detector.fires (run x t) ↔ t=date m ∧ Two.stopped p (Two.step p (Two.step p s))) ∧
    (∀t,detector.fires (y t) ↔
      t=date m ∧ Pair.stop p s.pc (Pair.changed (Pair.pairValue p s))=true) := by
  obtain ⟨_,_,g,t⟩ := impact p s e j r lit
  rw [outcome p s a h l] at g t
  obtain ⟨z,_,k⟩ := result p s a e h l
  exact ⟨only _ _ _ _,z,g,k,t⟩

end Rule30.LampStop.Bank.Dual.Single
