import Rule30.WatchHeadCanalSquareEffect

/-! The real generated head and each later operand are all
necessary on the marked tape. The equal high that an unmarked
input can send is genuinely rejected by the later checks. -/
namespace Rule30.SparseTag.Square.Pivot
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost pulse)
open Cable.Dual.Guard (Silent)
set_option maxRecDepth 4500

variable (n : Nat)

private theorem rankAt :
    (clock n (intact n)).E+age n=Rotor.Front.Pair.Compass.Queue.launch (address n) (payload n) :=
  arrival n

private theorem noMarkAt (q : Rotor.Front.Pair.Compass.Queue.Fast.Clock)
    (j t a : Nat) (v : Bits) (g : q.E+a=Rotor.Front.Pair.Compass.Queue.launch j (true::v))
    (h : t=q.P*a) :
    ¬q.Mark program.size 3 (Fork.viewed q (j+1) t 0) :=
  Fork.noMark g (Fork.contrast (t:=t) (d:=0) (m:=a) h) _ _

theorem erased :
    let q := clock n (intact n)
    ¬q.Mark program.size 3 (Fork.viewed q (address n+1) (time n) 0) :=
  noMarkAt (clock n (intact n)) (address n) (time n) (age n)
    ([false,false,false]++stream (Depth.arm ((3*Ratio.half (baseIndex n)+1)/2) false++
      Depth.group ((Ratio.half (baseIndex n)+1)/2)))
    (rankAt n) (by rw [time,(uniform n _).1,Tide.period])

theorem universal {x : Row} (w : Bits)
    (p : Cable.Ferry.Below x (sample n w) (point n)) :
    Cable.Duplex.Response x (time n) (x (point n) && Cable.Duplex.valid (trials n w)) := by
  have l := schedule n w
  have g := Cable.Duplex.pass (x:=x) l
    (fun i h => (p i h).trans (waiting n w i h))
  have d := Cable.Duplex.timeline l
  obtain ⟨u,v⟩ := Cable.Latch.reportsPass g (by omega)
  refine ⟨u,v,?_⟩
  intro e
  rw [←point,e] at g
  exact g.silent d

theorem shield {x : Row} (i : Nat) (z : Bool) (l : i<n)
    (p : Cable.Ferry.Below x (sample n (defect n i z)) (point n)) :
    Silent x (time n) := by
  apply (universal n _ p).2.2
  rw [no n i z l,Bool.and_false]

theorem direct {x : Row} (p : Cable.Ferry.Below x (sample n (intact n)) (point n)) :
    Cable.Duplex.Response x (time n) (x (point n)) := by
  have a := universal n _ p
  rw [yes,Bool.and_true] at a
  exact a

def control (n : Nat) := missing n (selected n)

theorem validControl : domain n (control n) := .inr ⟨_,(low n).1,rfl⟩

theorem flipped (w : Bits) :
    Cable.Duplex.Response (Fork.cut (clock n w) (address n+1) (time n))
      (time n) (!signal n w && Cable.Duplex.valid (trials n w)) := by
  rw [Fork.cut,location n w,actual]
  let y := flipCell (sample n w) (point n)
  have a : Cable.Ferry.Below y (sample n w) (point n) := by
    intro i h
    rw [show y=flipCell _ _ from rfl,flipCell,trial,if_neg (by omega)]
  have f := universal n _ a
  have e : y (point n)=(!signal n w) := by
    unfold y
    rw [flipCell,trial,if_pos rfl,contact n w]
  rw [e] at f
  exact f

theorem intervention :
    Silent (Fork.cut (clock n (intact n)) (address n+1) (time n)) (time n) := by
  apply (flipped n _).2.2
  rw [high,Bool.not_true,Bool.false_and]

theorem restore :
    let y := Fork.cut (clock n (control n)) (address n+1) (time n)
    Prefix.alarm.eventually y ∧ ∃j,lost y j := by
  have f := flipped n (missing n (selected n))
  rw [(low n).2,selectedPass] at f
  exact ⟨f.1.mpr rfl,f.2.1.mpr rfl⟩

theorem onlyRestore (w : Bits) (p : domain n w) :
    let y := Fork.cut (clock n w) (address n+1) (time n)
    (∃j,lost y j) ↔ w=control n := by
  dsimp only
  rw [(flipped n w).2.1,Bool.and_eq_true,accepted n p]
  constructor
  · rintro ⟨e,rfl|h⟩
    · rw [high] at e;cases e
    exact h
  rintro rfl
  exact ⟨by rw [control,(low n).2];rfl,.inr rfl⟩

end Rule30.SparseTag.Square.Pivot
