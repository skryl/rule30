import Rule30.QueueVetoTraceSingle

/-! All 2n+1 diagnosed writes are individually causal. On the n
reused sites the two writes are seven ticks apart. No edits occur
on the autonomous trajectory. -/
namespace Rule30.QueueVeto.Frontier.Trace
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

variable (w : Word) (b : Bool)

def cell (k : Nat) := inputSite w b-7*↑k-7
def tick (k : Nat) (late : Bool) := beginAt w b+(9*k+delay late)

theorem selector :
    Finish w b (edit (start fixed w b) (beginAt w b) (inputSite w b)) (!bit w b) := by
  have e := verdict w b true (List.replicate w.length (false,false)) (List.length_replicate ..)
  have a (n : Nat) : score (List.replicate n (false,false))=false := by
    induction n <;> simp_all only [List.replicate_zero,List.replicate_succ,
      score,Bool.xor_false,Bool.false_xor]
  rw [a,Bool.xor_false,Bool.xor_true] at e
  have q : record w b true (List.replicate w.length (false,false))=
      edit (start fixed w b) (beginAt w b) (inputSite w b) := by
    funext t
    rw [record,edit,driven,idle]
    rfl
  rwa [q] at e

theorem each (k : Nat) (h : k<w.length) (late : Bool) :
    Finish w b (edit (start fixed w b) (tick w b k late) (cell w b k)) (!bit w b) := by
  let m := w.length-k-1
  obtain ⟨d,v⟩ := counts k m late
  have g : (once k m late).length=w.length := by unfold m at *;omega
  have e := verdict w b false _ g
  rw [v,Bool.xor_false,Bool.xor_true] at e
  have q : record w b false (once k m late)=
      edit (start fixed w b) (tick w b k late) (cell w b k) := by
    funext t
    rw [record,tick,delayed,driven,single]
    rfl
  rwa [q] at e

variable (u v : Word) (p : Bool)

theorem writes (a : w=u++p::v) :
    let x := start fixed w b
    let k := u.length
    let i := cell w b k
    let s := tick w b k false
    let t := tick w b k true
    t=s+7 ∧ run x s i=p ∧ run x t i=(Duet.fold u (!b) ^^ p) := by
  subst w
  let w := u++p::v
  have g := Duet.Entry.inspect (u:=u) (v:=v) (p:=p) (input w b) (Duet.low _ _ _)
  have l (d : Nat) (h : d≤9) :
      run (start fixed w b) (beginAt w b+(9*u.length+d)) (cell w b u.length)=
        run (train w b) (9*u.length+d) (edge w.length-7*↑u.length-7) := by
    let i := edge w.length-7*↑u.length-7-↑(9*u.length+d:Nat)
    have z : (fixed w b).ray≤i := by
      change cut w.length≤i
      have f : w.length=u.length+(v.length+1) := by simp [w]
      unfold cut i edge
      omega
    rw [show cell w b u.length=point fixed w b (beginAt w b+(9*u.length+d)) i by
      unfold cell inputSite offset point i;omega,observe,staged _ _ _ _ i z,frame]
    congr 1
    unfold i
    omega
  exact ⟨by simp [tick,delay,Nat.add_assoc],(l 2 (by decide)).trans g.2.2.2.1,
    (l 9 (by decide)).trans g.2.2.2.2⟩

end Rule30.QueueVeto.Frontier.Trace
