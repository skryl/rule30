import Rule30.WatchHeadCanalOctetRaw

/-! The real generated head and each later operand are all
necessary on the marked tape. The equal high that an unmarked
input can send is genuinely rejected by the later checks. -/
namespace Rule30.SparseTag.Octet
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
    ([false,false,false]++stream (Depth.arm ((n+1)/2) false++Depth.group ((n+1)/2)))
    (rankAt n) (by rw [time,(uniform n _).1,Tide.period])

theorem intervention (w : Bits) (p : promised n w) :
    Silent (Fork.cut (clock n w) (address n+1) (time n)) (time n) := by
  rw [Fork.cut,location n w,actual]
  let y := flipCell (sample n w) (point n)
  have l := schedule n w
  have a : Cable.Ferry.Below y
      (Cable.Duplex.layout (K n) (time n) (trials n w)) (point n) := by
    intro i h
    rw [show y=flipCell _ _ from rfl,flipCell,trial,if_neg (by omega)]
    exact waiting n w i h
  have f := Cable.Duplex.pass l a
  have e : y (point n)=(!signed n w) := by
    unfold y
    rw [flipCell,trial,if_pos rfl,contact n w]
  have v : (!signed n w && Cable.Duplex.valid (trials n w))=false := by
    rcases p with rfl|⟨i,h,z,rfl⟩
    · rw [high,Bool.not_true,Bool.false_and]
    rw [reject n i z h,Bool.and_false]
  rw [←point,e,v] at f
  exact f.silent (Cable.Duplex.timeline l)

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
  rw [reject n i z l,Bool.and_false]

theorem direct {x : Row} (p : Cable.Ferry.Below x (sample n (intact n)) (point n)) :
    Cable.Duplex.Response x (time n) (x (point n)) := by
  have a := universal n _ p
  rw [accept,Bool.and_true] at a
  exact a

end Rule30.SparseTag.Octet
