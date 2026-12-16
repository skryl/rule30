import Rule30.TagRelayApexShuttleReuse

/-! The input consists of X/Y records and a trailing zero. One
command depends on each record, its index and the number of records.
There is no precomputed queue or halt date. The periodic western
control depends on the input word. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle.Load
open ForwardLoom.Bobbin
open HiddenTile.Ivy.Fifo (Word line)
open HiddenTile.Holly.Home.Sixteen (placed)
set_option Elab.async false

def board (u : Word) := Stream.input (commands (jobs u.reverse)) waiting

theorem prepared (u : Word) : Prepared (jobs u.reverse) (board u) waiting := placed _ _

/-- The literal word determines the western period. Input data never
enter the choice of the eastern phase. -/
theorem periodic (u : Word) :
    ∃p : Encoding,∀w,Prepared (jobs u.reverse) (p.row w) waiting :=
  (repeating u.reverse).encoding (by unfold period;omega) (fun _ => waiting)

variable {x : Row} {l m r : Nat}

theorem measured (g : Prepared (jobs (records r m l)) x waiting)
    (h : Fits l m r) (k : Nat) :
    let v := records r m l
    let n := v.length+k
    fifo (cursor v n) (Spool.read (run x (541959*n)))=pops (output m r) k := by
  dsimp only
  rw [observe g]
  exact (follows h k).2

theorem all_ticks (g : Prepared (jobs (records r m l)) x waiting)
    (h : Fits l m r) (t : Nat) :
    Stamp.detector.fires (run x t) ↔
      ∃k,t=541959*((records r m l).length+k) ∧ (pops (output m r) k).ones=[] := by
  rw [detect g]
  let v := records r m l
  have c (k : Nat) : label v (v.length+k)=5 ↔ (pops (output m r) k).ones=[] := by
    rw [←(follows h k).2]
    exact empty_iff _ _ (follows h k).1
  constructor
  · rintro ⟨n,t,z⟩
    by_cases a : v.length≤n
    · exact ⟨n-v.length,by rw [Nat.add_sub_of_le a];exact t,
        (c _).mp (by rw [Nat.add_sub_of_le a];exact z)⟩
    exact False.elim ((before v n (by omega)).2 z)
  rintro ⟨n,a,z⟩
  exact ⟨_,a,(c _).mpr z⟩

theorem halts (g : Prepared (jobs (records r m l)) x waiting)
    (h : Fits l m r) :
    Stamp.detector.eventually x ↔ ∃t,line source (Fifo.load (records l m r)) t=[] := by
  rw [equivalent h]
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨n,_,z⟩ := (all_ticks g h _).mp p
    exact ⟨n,z⟩
  rintro ⟨n,z⟩
  exact ⟨_,(all_ticks g h _).mpr ⟨n,rfl,z⟩⟩

theorem direct (h : Fits l m r) :
    Stamp.detector.eventually (board (records l m r)) ↔
      ∃t,line source (Fifo.load (records l m r)) t=[] := by
  have g := prepared (records l m r)
  rw [reverse] at g
  exact halts g h

theorem realization (h : Fits l m r) :
    let u := records l m r
    ∃p : Encoding,
      (∀k,fifo (cursor u.reverse (u.length+k)) (Spool.read (run (p.row u) (541959*(u.length+k))))=
        pops (Fifo.count 1 u) k) ∧
      (∀t,Stamp.detector.fires (run (p.row u) t) ↔
        ∃k,t=541959*(u.length+k) ∧ (pops (Fifo.count 1 u) k).ones=[]) ∧
      (Stamp.detector.eventually (p.row u) ↔ ∃t,line source (Fifo.load u) t=[]) := by
  dsimp only
  obtain ⟨p,a⟩ := periodic (records l m r)
  rw [reverse] at a
  have g := a (records l m r)
  refine ⟨p,?_,?_,halts g h⟩
  · rw [counted h,reverse,show (records l m r).length=(records r m l).length by
      rw [length,length];omega]
    exact measured g h
  rw [counted h,show (records l m r).length=(records r m l).length by rw [length,length];omega]
  exact all_ticks g h

end Rule30.TagRelay.Apex.Pin.Shuttle.Load
