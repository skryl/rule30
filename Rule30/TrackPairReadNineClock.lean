import Rule30.TrackPairReadNineReader

/-! The same nine states and single bit on every tick work for
both universal interpreters. Only the address uses the fixed table. -/
namespace Rule30.TrackPairRead.Nine
open Rotor.Front.Pair.Compass
open Single (span depth jump finish distance Begins)
open TrackFlag
open TrackFlag.Glide (P firstRule)
open Pulse (Word)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 2500000

def address (p : CTS.Program) (t : Nat) : Int :=
  let e := Walk.epoch p t
  let o := Walk.offer p e
  let s := P p*Walk.phase e o
  let m := Single.length p e
  let k := 2*Single.length p (e+1)-2*m
  let a := if o.isSome ∧ s-3≤t then 1 else 0
  let d := 2*m+min k (a+extra (s+m) (Walk.edge p e) t)
  ↑t+1-↑d

theorem addressCorrect (p : CTS.Program) : address p=path p := by
  funext t
  have a : (Walk.request p (Walk.epoch p t)).isSome=true ↔ Walk.valid p (Walk.epoch p t) := by
    unfold Walk.request
    split <;> simp_all
  simp only [address,Walk.offerCorrect,a,Single.length,Single.offsetCorrect]
  rfl

theorem bounded (p : CTS.Program) (t : Nat) :
    -31-↑(t.log2:Nat)≤address p t-↑t ∧ address p t-↑t≤ -11 := by
  have a := Short.ascending (Nat.div_le_self t (P p))
  have b := distance p (Walk.epoch p t)
  have z := Single.small p (Walk.epoch p t+1)
  have d : 16*Walk.epoch p t≤t.log2 := by unfold Walk.epoch;omega
  have h : 12≤depth p (Walk.epoch p t) := by unfold depth span;omega
  have k : depth p (Walk.epoch p t+1)≤12*(Walk.epoch p t+2)+8 := by
    unfold depth span;omega
  rw [addressCorrect,path,level,amount]
  omega

theorem speedBound (p : CTS.Program) (t : Nat) :
    address p (t+1)=address p t ∨ address p (t+1)=address p t+1 := by
  rw [addressCorrect]
  exact speed p t

def sample (p : CTS.Program) (x : Row) (t : Nat) := run x t (address p t)

theorem observed (p : CTS.Program) (x : Row) : sample p x=view p x := by
  funext t
  rw [sample,addressCorrect]
  rfl

theorem recurring {p : CTS.Program} (a : Begins p) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ Reader.hit (sample p ((Queue.code p).row w)) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  simp only [observed,Reader.atTick]
  exact tail a w cut

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ Reader.hit (sample Fixed.source x) t=true) ↔ Two.CM.Terminates p s :=
  (recurring (Single.begins (firstRule Fixed.P)) _ cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twin (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ Reader.hit (sample Twin.Fixed.program x) t=true) ↔ Two.CM.Terminates p s :=
  (recurring (Single.begins (firstRule Twin.Fixed.P)) _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackPairRead.Nine
