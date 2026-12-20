import Rule30.TrackSpoolQuotientDelayPaceChargeSign
import Rule30.TrackSpoolQuotientDelayPaceChargeRollSource

/-!
Localize both stored writes without the phase, the length or the
elapsed cycle count. The second event uses the same 15-bit signature,
either just ending or one tick old, and one neighboring low cell.
The external numerical reader still uses timing for the full suffix.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Charge.Sign
open Order (Word)
open HiddenTile.Relay (put)
open Ruler (frame)

def second (f : Nat → Row) (k : Int) (r : Nat) :=
  (Mark f k r ∨ Mark f k (r-1)) ∧ f r (k-1)=false

def Second (f : Nat → Row) (k : Int) (r : Nat) :=
  second f k r ∧ ∀t,t<r → ¬second f k t

variable {f g : Nat → Row} {j : Int} {t r : Nat} {b d : Bool}

theorem Second.unique (a : Second f j t) (c : Second f j r) : t=r := by
  have l : ¬t<r := fun h => c.2 t h a.1
  have u : ¬r<t := fun h => a.2 r h c.1
  omega

theorem same (h : ∀i,i≤t → f i j=g i j) (l : r≤t) : Mark f j r ↔ Mark g j r := by
  apply exists_congr
  intro e
  rw [Seen,Seen]
  refine and_congr_right fun a => ?_
  apply forall_congr'
  intro i
  rw [h _ (by omega)]

theorem earlier (a : First f j t) (h : ∀i,i≤t → f i j=g i j) : First g j t := by
  refine ⟨(same h (Nat.le_refl t)).mp a.1,?_⟩
  intro i k m
  exact a.2 i k ((same h (by omega)).mpr m)

theorem advance (a : First f j t)
    (l : ∀i,i<Roll.pause d → f (t+i) (j-1)=true)
    (z : f (t+Roll.pause d) (j-1)=false) : Second f j (t+Roll.pause d) := by
  refine ⟨⟨?_,z⟩,?_⟩
  · cases d
    · right;exact a.1
    left;exact a.1
  intro i k m
  by_cases p : i<t
  · rcases m.1 with e|e
    · exact a.2 i p e
    exact a.2 _ (by omega) e
  have q := l (i-t) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at q
  exact Bool.false_ne_true (m.2.symm.trans q)

theorem identify (x : Row) (j : Int) (b : Bool) (w : Word) :
    let y := Queue.load x j b w
    let r := Queue.outTime b w
    First (frame y) (port j) r ∧ Seen (frame y) (port j) r b := by
  obtain ⟨_,a,g⟩ := Queue.contact x j b w
  exact detect a.1 g.2.1

theorem both (x : Row) (j : Int) (b d : Bool) (w : Word) :
    let y := Roll.load x j b (d::w)
    First (frame y) (port j) (Queue.outTime b (d::w)) ∧
    Second (frame y) (port j) (Roll.endTime b d d w) := by
  have u := (identify (Roll.reserve x j (d::w).length) j b (d::w)).1
  have h := Roll.normal (Roll.contact x j b d w)
  refine ⟨u,advance (d:=d) u ?_ ?_⟩
  · intro i l
    rw [Ruler.add]
    exact h.2.1 i l
  rw [Ruler.add]
  exact h.2.2.1

theorem source {x : Row} {w : Word} {s : Nat}
    (c : First (frame (Roll.load x j b (d::w))) (port j) r)
    (h : Second (frame (Roll.load x j b (d::w))) (port j) s) :
    let y := Roll.load x j b (d::w)
    let a := Tag.state Dense.program Dense.start (Dense.pairs (b::d::w))
    Queue.result (w.length+1) r=CTS.next a ∧ Roll.output w.length s=CTS.next (CTS.next a) ∧
    frame y (r-14) (port j)=b ∧ frame y s (port j+1)=d := by
  obtain ⟨l,u⟩ := both x j b d w
  rw [unique c l,h.unique u]
  have v := Roll.live x j b d w
  let z := Roll.reserve x j (d::w).length
  exact ⟨(Queue.source (Queue.contact z j b (d::w)).2.1).1,
    Roll.source (Roll.first x j b d w),flag (identify z j b (d::w)).2,v.2.1⟩

theorem altered (x : Row) (j : Int) (b d : Bool) (w : Word) (v : Bool) :
    let y := Roll.load x j b (d::w)
    let r := Queue.outTime b (d::w)
    let z := put (frame y r) (port j-1) (!v)
    let f := Roll.resume y z r
    First f (port j) r ∧ Second f (port j) (Roll.endTime b d v w) := by
  let y := Roll.load x j b (d::w)
  let r := Queue.outTime b (d::w)
  let z := put (frame y r) (port j-1) (!v)
  have h (i : Nat) (l : i≤r) : frame y i (port j)=Roll.resume y z r i (port j) := by
    by_cases p : i<r
    · rw [Roll.resume,if_pos p]
    rw [show i=r by omega,Roll.resume,if_neg (by omega),Nat.sub_self,Ruler.origin]
    unfold z
    rw [put,if_neg (by omega)]
  have a := earlier (both x j b d w).1 h
  have e := (Roll.trial x j b d w v).2
  refine ⟨a,advance (d:=v) a ?_ ?_⟩
  · intro i l
    rw [Roll.resume,if_neg (by omega),Nat.add_sub_cancel_left]
    exact e.2.1 i l
  rw [Roll.resume,if_neg (by omega),Nat.add_sub_cancel_left]
  exact e.2.2.1

end Rule30.TrackSpool.Quotient.Delay.Pace.Charge.Sign
