import Rule30.LampStopBankDualCause

/-!
Every valid counter bank has at least one retained mark. Its exact
number of live marks encodes the decremented value. Clearing any
one of them also reverses the later stored high bit when the first
branch is nonzero.
-/
namespace Rule30.LampStop.Bank.Dual
open TrackSpool
open TrackSpool.Duo.Twins
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
set_option Elab.async false
set_option maxHeartbeats 2300000

theorem length_stream (x : Row) (m i l : Nat) : (stream x m i l).length=l := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih => rw [stream,List.length_cons,ih]

theorem size (d : Bool) (u : Twin.Bank) :
    ((Twin.halve d false u).map (Twin.hit d)).count true=(Twin.size d u+1)/2 := by
  rw [List.count_eq_countP,List.countP_map]
  have f : (fun b => b == true) ∘ Twin.hit d=Twin.hit d := by
    funext a;cases h : Twin.hit d a <;> simp [h]
  rw [f,List.countP_eq_length_filter,←Twin.size,Twin.size_halve,if_pos rfl];rfl

theorem find (x : Row) (m l k : Nat) (h : (tape x m l).count true=2^k) :
    ∃j,j<l ∧ raw x m j=true := by
  obtain ⟨j,g⟩ := List.mem_iff_getElem?.mp (List.count_pos_iff.mp
    (show 0<(tape x m l).count true by rw [h];exact Nat.two_pow_pos _))
  have r : j<l := by
    obtain ⟨r,_⟩ := List.getElem?_eq_some_iff.mp g
    rw [tape,length_stream] at r;exact r
  rw [nth _ _ _ _ r] at g
  exact ⟨j,r,Option.some.inj g⟩

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n)) {u v : Twin.Bank}
  {x : Row} (e : Ready p s.pc u v x) (a : Twin.Fit s u)
include e a

theorem population :
    (tape x (count u v) u.length).count true=2^(Twin.value s (Twin.axis (p s.pc))-1) := by
  rw [display p s.pc e,size,a,Twin.firstPower]

theorem exists_mark :
    ∃j,j<u.length ∧ raw x (count u v) j=true :=
  find _ _ _ _ (population p s e a)

theorem store (j : Nat) (r : j<u.length) (lit : raw x (count u v) j=true)
    (k : tested p s=false) :
    let m := count u v
    let b := Pair.stored x (2*u.length) v.length
    b=(keep p s.pc && decide (Twin.value s (Twin.axis (p s.pc))-1=0)) ∧
    altered x m j (High.tick (2*u.length)) (High.site m (v.length+1))=(!b) := by
  let g := front (Twin.axis (p s.pc)) (keep p s.pc) u
  let w := tail p s.pc v
  have d : ∀i<cut (g++w).length,x i=Bank.board zero (g++w) (Pair.stop p s.pc) i := by
    change ∀i<cut (slots p s.pc u v).length,x i=board p s.pc u v i
    rw [width];exact e
  have val : scan zero g=
      ⟨tested p s,keep p s.pc && decide (Twin.value s (Twin.axis (p s.pc))-1=0)⟩ := by
    dsimp only [g]
    rw [equivalent,Pair.firstValue a]
    rfl
  have low : (scan zero g).lo=false := by rw [val];exact k
  have r0 := (High.gate zero g w (Pair.stop p s.pc) d low).1
  rw [show (g++w).length=count u v from width p s.pc u v,
    show g.length=2*u.length from length _ _ _,show w.length=v.length+1 by simp [w,tail,Pair.back]] at r0
  have change := (impact p s e j r lit).2.1 low
  exact ⟨r0.trans (congrArg Quad.Q.hi val),change.trans (congrArg Bool.not r0.symm)⟩

end Rule30.LampStop.Bank.Dual
