import Rule30.DoubleRelayBobbinTrackHeddleTrioDriveGate

/-! A row-local reader for the complete tape and the actual appendant at every phase. The full cyclic cursor can be recovered by counting the records modulo the table length. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
open Hold (Safe field width seed)
open Center.Reverse (word)
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {x : Row} {b : Bool}

namespace Drive
variable {d : Deck}
structure Snapshot where
  slot : Nat
  tape : List Bool
  app : List Bool
  deriving DecidableEq

def scan (x : Row) : Option Snapshot :=
  if phase x=6 then some ⟨0,[x 2,x 1],if x 2 then [x 0,x 1] else []⟩
  else if phase x=11 then
    some ⟨1,if x 1 then [x 0] else [x 0,x 1,x 2],[x 0]⟩
  else if phase x=12 then
    some ⟨2,if x 1 then [x 1] else [x 1,x 2,x 0],if x 1 then [x 3,x 0] else []⟩
  else none

def date (k : Nat) := 11*(k/3)+(if k%3=0 then 0 else if k%3=1 then 3 else 5)
def receipt (k : Nat) (q : Config d.table) : Snapshot :=
  ⟨k%3,q.tape,if q.tape.head?.getD false then d.table.rules q.phase else []⟩
def machine (d : Deck) (x : Row) (k : Nat) :=
  iterateSource CTS.next (d.atStart 0 (x 2)) k

theorem marker (r : Ready x) (t : Nat) :
    phase (run x t)=12 ↔ t%11=5 := by
  have g := r.always t
  rw [phase,g.fixed,g.base (-5) (by decide),g.base (-4) (by decide)]
  rw [show (96:Int)+39*↑(t%11)+(-5- -3)=94+39*↑(t%11) by omega,
    show (96:Int)+39*↑(t%11)+(-4- -3)=95+39*↑(t%11) by omega]
  exact (show ∀i : Fin 11,stripe i.val=12 ↔ i.val=5 by decide +kernel) ⟨t%11,by omega⟩

theorem block (n : Nat) (r : Ready x) (g : Pins x (d.command n)) :
    scan x=some (receipt (3*n) (d.atStart n (x 2))) ∧
    scan (run x 3)=some (receipt (3*n+1) (d.atMid n (x 2))) ∧
    scan (run x 5)=some (receipt (3*n+2) (d.atEnd n (x 2))) := by
  have p : phase x=6 := (markers r 0).1.mpr rfl
  have q : phase (run x 3)=11 := (markers r 3).2.1.mpr rfl
  have s : phase (run x 5)=12 := (marker r 5).mpr rfl
  obtain ⟨u,v,w⟩ := d.rules n
  have a := g.b
  have f := g.d1
  have z := g.d2
  have c := g.write
  have m : (3*n+1)%3=1 := by omega
  have l : (3*n+2)%3=2 := by omega
  cases h : x 2 <;>
    simp [scan,receipt,Deck.atStart,Deck.atMid,Deck.atEnd,Deck.cfg,mid,last,p,q,s,
      g.second,r.2.2.1,g.a,g.b,g.c,g.d0,g.d1,g.d2,h,u,v,w,m,l] at *
  exact c

theorem startAt (h : Runs d x) (n : Nat) :
    machine d x (3*n)=d.atStart n (beginBit x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold machine at *
    rw [Nat.mul_succ,show 3*n+3=3*n+1+1+1 by omega,
      CTS.lastStep,CTS.lastStep,CTS.lastStep,ih,(d.pop ..).1,(d.pop ..).2.1,(d.pop ..).2.2,
      beginBit,beginBit,Nat.mul_succ,run_add,(h.pins n).later]

theorem checkpoints (h : Runs d x) (n : Nat) :
    machine d x (3*n+1)=d.atMid n (beginBit x n) ∧
    machine d x (3*n+2)=d.atEnd n (beginBit x n) := by
  have p := startAt h n
  unfold machine at *
  rw [CTS.lastStep,p,(d.pop ..).1,show 3*n+2=3*n+1+1 by omega,CTS.lastStep,
    CTS.lastStep,p,(d.pop ..).1,(d.pop ..).2.1]
  exact ⟨rfl,rfl⟩

theorem read (h : Runs d x) (k : Nat) :
    scan (run x (date k))=some (receipt k (machine d x k)) := by
  obtain ⟨n,rfl|rfl|rfl⟩ := split k
  · rw [startAt h,show date (3*n)=11*n by unfold date;split <;> omega]
    exact (block n (h.ready.returning n) (h.pins n)).1
  · rw [(checkpoints h n).1,show date (3*n+1)=11*n+3 by unfold date;split <;> simp_all <;> omega,
      run_add]
    exact (block n (h.ready.returning n) (h.pins n)).2.1
  rw [(checkpoints h n).2,show date (3*n+2)=11*n+5 by unfold date;split <;> simp_all <;> omega,
    run_add]
  exact (block n (h.ready.returning n) (h.pins n)).2.2

end Drive

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
