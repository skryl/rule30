import Rule30.TrackQuorumBankResult
import Rule30.TrackQuorumScan

/-! The pilot can use a single auxiliary orbit of the fixed, finite
header. Its dynamics are independent of the observations. Each
successful comparison uses a later point on this orbit within
the same doubling of absolute time. -/
namespace Rule30.TrackQuorum.Bank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackLyric.West
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

def master (p : CTS.Program) : Nat → Nat
  | 0 => seed p
  | r+1 => Scan.act (master p r)

def page (p : CTS.Program) (n t : Nat) :=
  let d := period p*n+1
  master p (d+t) >>> (d+d+t)

theorem rawMaster (p : CTS.Program) (r : Nat) (i : Int) :
    Scan.cell (master p r) i=run (Queue.panel p).e.seed r (i-r) := by
  induction r generalizing i with
  | zero =>
    rw [master,Int.natCast_zero,Int.sub_zero,run,Scan.cell]
    split
    · rename_i h
      rw [seedBit,Int.toNat_of_nonneg h]
    exact ((Queue.panel p).e.start.2 _ (show i<0 by omega)).symm
  | succ r ih =>
    rw [master,Scan.update,ih,ih,ih,run,step,
      show i-↑(r+1:Nat)-1=i-2-↑r by omega,show i-↑(r+1:Nat)+1=i-↑r by omega,
      show i-↑(r+1:Nat)=i-1-↑r by omega]

theorem masterBit (p : CTS.Program) (r i : Nat) :
    (master p r).testBit i=run (Queue.panel p).e.seed r (↑i-r) := by
  have h := rawMaster p r i
  rwa [Scan.cell,if_pos (by omega),show (↑i:Int).toNat=i by omega] at h

theorem pageBit (p : CTS.Program) (n t i : Nat) :
    (page p n t).testBit i=run ((Queue.panel p).stream n) t i := by
  let d := period p*n+1
  have h := congrFun (Ruler.add (Queue.panel p).e.seed d t) ((i:Int)-t)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at h
  change (master p (d+t) >>> (d+d+t)).testBit i=_
  rw [Nat.testBit_shiftRight,masterBit,
    show (↑(d+d+t+i):Int)-↑(d+t)=↑i-↑t+↑(d+t) by omega,h,(Queue.panel p).fromSeed]
  rfl

theorem once (p : CTS.Program) (n t : Nat) : page p n t=replay p n t :=
  Nat.eq_of_testBit_eq fun i => (pageBit p n t i).trans (replayBit p n t i).symm

theorem memory (p : CTS.Program) (r : Nat) :
    master p r<2^((Queue.data p).length+2+2*r) := by
  apply fits
  intro i h
  rw [masterBit]
  have a : ∀j>Queue.stop p,(Queue.panel p).e.seed j=false := HeadSplit.above _ _
  have y := (Pulse.dark a r).2 ((i:Int)-↑r-↑r) (by unfold Queue.stop;omega)
  rwa [Ruler.frame,Int.sub_add_cancel] at y

def query (p : CTS.Program) (f : Stream) (k : Nat) :=
  let t := date p k
  let n := estimate p f k
  decide (n≤8^k) && decide (full p still f t=page p n t)

theorem shared (p : CTS.Program) (f : Stream) (k : Nat) : query p f k=test p f k := by
  rw [query,test]
  rw [once]

theorem recognized (p : CTS.Program) (w : Word) (k : Nat) :
    query p (trace p w) k=true ↔ w.length≤k := by rw [shared,tested]

theorem timely (p : CTS.Program) {k n : Nat} (a : n≤8^k) :
    let t := date p k
    let r := period p*n+1+t
    t<r ∧ r≤2*t ∧ r<date p (k+1) ∧ r<Clock.boot p k := by
  have u := duration p a
  have l := schedule p k
  dsimp only;omega

end Rule30.TrackQuorum.Bank
