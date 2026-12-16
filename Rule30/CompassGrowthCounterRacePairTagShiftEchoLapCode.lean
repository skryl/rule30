import Rule30.CompassGrowthCounterRacePairTagShiftEchoLapParse

/-!
Uniform finite-patch encoder. It uses the same periodic western
exterior and blank eastern exterior at every size. The marked
and finite inputs at a given size use exactly the same interval.
The cursor is an extra observer, separate from the fixed alarm.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Parse
open Echo.Parse (low)
open Payload (port)

def install : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start w := low (size w) (Payload.Parse.index w+1) (pairs w)
  data w := Echo.Parse.patch (size w) (Payload.Parse.index w+1) (pairs w)
    (Payload.Parse.mark w) (Payload.Parse.data w)

variable {n m c i j k : Nat} {b : Bool} {v : Stream}

theorem installed (a : room n (m+1) c) (b : Bool) (v : Stream) :
    let w := input c m b v
    install.row w=row n m c b (Payload.Parse.data w) := by
  dsimp only [row]
  obtain ⟨h,k,q,d⟩ := coordinates a b v
  funext p
  rw [Encoding.row]
  dsimp only [install]
  rw [h,k,q,d]
  split
  · rename_i l
    rw [Stop.exterior_read,Echo.Parse.outer a l]
    apply Queue.Flare.same
    unfold low Payload.Parse.low Race.start Payload.phaseIn at l ⊢
    omega
  split
  · simp only [Echo.Parse.patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show low n (m+1) c+↑(p-low n (m+1) c).toNat=p by omega]
  rename_i l
  simp only [Echo.Parse.patch,List.length_ofFn] at l
  rw [blank a _ _ p (by omega)]
  simp [Watched.code,Period.read]

theorem same_shape (a : room n (m+1) c) (b d : Bool) (v u : Stream) :
    let z := input c m b v
    let w := input c m d u
    install.start z=install.start w ∧ (install.data z).length=(install.data w).length := by
  dsimp only [install]
  obtain ⟨h,k,e,_⟩ := coordinates a b v
  obtain ⟨p,q,f,_⟩ := coordinates a d u
  simp only [Echo.Parse.patch,List.length_ofFn,h,k,p,q,e,f]
  exact ⟨trivial,trivial⟩

theorem exact_alarm (a : room n (m+1) c) (b : Bool) (v : Stream) :
    let w := input c m b v
    Halts CTS.next CTS.halted (CTS.initial program w) ↔ Column.sounds (Column.line (install.row w)) := by
  dsimp only
  rw [installed a]
  have h := verdict a b (Payload.Parse.data (input c m b v))
  rw [roundtrip a] at h
  exact h

theorem capacity (m : Nat) : 2*(m+1)≤pairsFor (m+1) := by
  have q : 0<4096^((Payload.span (m+1)+11)/12) := Nat.pow_pos (by decide)
  have e := Nat.mul_le_mul_left (6*(m+1)+12) q
  unfold pairsFor;omega

theorem commands (a : sufficient n (m+1) c) (p : 2*(m+1)≤c) (b : Bool) (v : Stream)
    (l : openGroup c (m+1) b (2*i)) :
    let w := input c m b v
    ∃x y,report (run (install.row w)) (startAt n m c) (22*i)=some (x,y) ∧
      x.length=6 ∧ y.length=6 ∧
      ∀u<6,(source w (12*i+u)).tape.head?=x[u]? ∧
        (source w (12*i+6+u)).tape.head?=y[u]? := by
  dsimp only
  rw [installed a.1]
  have h := heads (setup a b (Payload.Parse.data (input c m b v))) p l
  rw [roundtrip a.1] at h
  exact h

theorem every_message (m : Nat) (b : Bool) (v : Stream) :
    let c := pairsFor (m+1)
    let n := scaleFor (m+1)
    let w := input c m b v
    let z := install.row w
    (∀j≤m,∀k,contact (run z) n m c j k=v j) ∧
    (∀i,openGroup c (m+1) b (2*i) →
      ∃x y,report (run z) (startAt n m c) (22*i)=some (x,y) ∧ x.length=6 ∧ y.length=6 ∧
        ∀u<6,(source w (12*i+u)).tape.head?=x[u]? ∧
          (source w (12*i+6+u)).tape.head?=y[u]?) ∧
    (Halts CTS.next CTS.halted (CTS.initial program w) ↔ Column.sounds (Column.line z)) := by
  refine ⟨?_,fun _ l => commands (fits _) (capacity _) b v l,exact_alarm (fits _).1 b v⟩
  intro j l k
  rw [installed (fits _).1,raw (setup (fits _) _ _) l,bits (fits _).1 b v l]

end Parse

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
