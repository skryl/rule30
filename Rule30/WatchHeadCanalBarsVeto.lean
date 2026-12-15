import Rule30.WatchHeadCanalBarsEffect

/-! The fixed absolute contact is the real moving marked ray on
every positive trajectory. At that date one cell can erase the
mark and veto both untimed detectors forever. -/
namespace Rule30.SparseTag.Square.Bars
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost pulse)
open Cable.Dual.Guard (Silent)
open Cable.Duplex (Response valid)
open Pivot (domain)
set_option maxRecDepth 4500

variable (n : Nat) (xs w : Bits)

def cutHead := Fork.cut (clock n xs w) (tapIndex n xs) (contact n xs)

private theorem noMarkAt (q : Rotor.Front.Pair.Compass.Queue.Fast.Clock)
    (j t a : Nat) (v : Bits) (g : q.E+a=Rotor.Front.Pair.Compass.Queue.launch j (true::v))
    (h : t=q.P*a) :
    ¬q.Mark program.size 3 (Fork.viewed q (j+1) t 0) :=
  Fork.noMark g (Fork.contrast (t:=t) (d:=0) (m:=a) h) _ _

theorem erased :
    let q := clock n xs (intact n)
    ¬q.Mark program.size 3 (Fork.viewed q (tapIndex n xs) (contact n xs) 0) := by
  have e := arrival n xs
  rw [←initialRank n xs _ (.inl (.inl rfl))] at e
  exact noMarkAt (clock n xs (intact n)) (addressAt n xs.length (highs xs)) (contact n xs)
    (epoch n xs) ([false,false,false]++stream (pairs xs.length++
      (Depth.arm ((3*Ratio.half (baseIndex n)+1)/2) false++Depth.group ((Ratio.half (baseIndex n)+1)/2))))
    e rfl

theorem universal {x : Row}
    (p : Cable.Ferry.Below x (sample n xs w) (point n xs.length)) :
    Response x (contact n xs) (x (point n xs.length) && valid (trials n xs w)) := by
  have l := schedule n xs w
  have a := waiting n xs w
  rw [←installedAt n xs] at p a
  have g := Cable.Duplex.pass (x:=x) l (fun i h => (p i h).trans (a i h))
  have d := Cable.Duplex.timeline l
  obtain ⟨u,v⟩ := Cable.Latch.reportsPass g (by omega)
  rw [installedAt] at u v
  refine ⟨u,v,?_⟩
  intro e
  rw [installedAt,e] at g
  exact align n xs 0 (g.silent d)

theorem shield {x : Row} (i : Nat) (z : Bool) (l : i<n)
    (p : Cable.Ferry.Below x (sample n xs (defect n i z)) (point n xs.length)) :
    Silent x (contact n xs) := by
  apply (universal n xs _ p).2.2
  rw [reject n xs i z l,Bool.and_false]

theorem direct {x : Row} (p : Cable.Ferry.Below x (sample n xs (intact n)) (point n xs.length)) :
    Response x (contact n xs) (x (point n xs.length)) := by
  have a := universal n xs _ p
  rw [accept,Bool.and_true] at a
  exact a

theorem flipped (p : domain n w) :
    Response (cutHead n xs w) (contact n xs) (!valueAt n xs w && valid (trials n xs w)) := by
  rw [cutHead,Fork.cut,location n xs w,actual]
  let y := flipCell (sample n xs w) (point n xs.length)
  have a : Cable.Ferry.Below y (sample n xs w) (point n xs.length) := by
    intro i h
    rw [show y=flipCell _ _ from rfl,flipCell,trial,if_neg (by omega)]
  have f := universal n xs _ a
  have e : y (point n xs.length)=(!valueAt n xs w) := by
    unfold y
    rw [flipCell,trial,if_pos rfl,observed n xs w p]
  rw [e] at f
  exact f

theorem intervention : Silent (cutHead n xs (intact n)) (contact n xs) := by
  apply (flipped n xs _ (.inl (.inl rfl))).2.2
  rw [valueAt,high,Bool.not_true,Bool.false_and]

theorem restore :
    let x := cutHead n xs (control n xs)
    Prefix.alarm.eventually x ∧ ∃j,lost x j := by
  have f := flipped n xs _ (validControl n xs)
  have u : valueAt n xs (control n xs)=false := (low ..).2
  rw [u,selectedPass] at f
  exact ⟨f.1.mpr rfl,f.2.1.mpr rfl⟩

theorem onlyRestore (p : domain n w) :
    (∃j,lost (cutHead n xs w) j) ↔ w=control n xs := by
  rw [(flipped n xs w p).2.1,Bool.and_eq_true,accepted n xs w p]
  constructor
  · rintro ⟨e,rfl|h⟩
    · rw [valueAt,high] at e;cases e
    exact h
  rintro rfl
  have u : valueAt n xs (control n xs)=false := (low ..).2
  exact ⟨by rw [u];rfl,.inr rfl⟩

end Rule30.SparseTag.Square.Bars
