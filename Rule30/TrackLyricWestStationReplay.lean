import Rule30.TrackLyricWestStationCost

/-! The independent numerical replay can skip whole tap periods. A
uniform delay puts the receiver's notification after both the actual
terminal clearance and all of its reference samples. -/
namespace Rule30.TrackLyric.West.Station
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1300

theorem reduced (p : CTS.Program) (w : Word) (i n : Nat) :
    let a := Queue.panel p
    let x := (Queue.code p).row w
    let m := n%2^(i+1)
    run x (a.P*n) (a.tap i+↑(a.P*n))=run x (a.P*m) (a.tap i+↑(a.P*m)) := by
  let a := Queue.panel p
  let x := (Queue.code p).row w
  let m := n%2^(i+1)
  change a.after x n (a.tap i)=a.after x m (a.tap i)
  unfold x
  rw [Queue.encoded,Queue.install,Queue.Panel.deck,a.clock,a.clock]
  have d : Queue.launch 0 w+n=Queue.launch 0 w+m+2^i*(2*(n/2^(i+1))) := by
    rw [←Nat.mul_assoc,←Nat.pow_succ,Nat.add_assoc,Nat.mod_add_div]
  rw [d,a.stride,decide_eq_false (by omega),Bool.xor_false]

def deadline (p : CTS.Program) (k : Nat) := 12*period p*8^k

theorem sampled (p : CTS.Program) (k : Nat) : time p (3*k+2)<deadline p k := by
  have u := (readings p k).2 _ 0 (Nat.le_refl _) (Nat.two_pow_pos _)
  rw [Nat.mul_zero] at u
  unfold deadline
  omega

theorem cleared {p : CTS.Program} {w : Word} {k t : Nat}
    (o : opening p w k t) (e : line p w k=[]) :
    t+period p*Queue.skip (3*k) false<deadline p k := by
  have l := Rapid.deadline o e
  have a := Nat.mul_le_mul_left (period p) l
  rw [Nat.mul_succ] at a
  have z := Nat.mod_add_div t (period p)
  rw [West.Clock.sync o,Nat.zero_add] at z
  have b : Queue.skip (3*k) false=8^k+8^k*2 := by
    rw [Queue.skip,if_neg (by decide),Nat.pow_succ,Nat.pow_mul]
  rw [deadline,Nat.mul_assoc 12,b,Nat.mul_add,←Nat.mul_assoc (period p)]
  have := positive p
  omega

def notify (p : CTS.Program) (s : Nat → Bool) (t : Nat) :=
  ∃k,t=deadline p k ∧ register p s k≠none ∧ halted p s k

theorem delayed (p : CTS.Program) (w : Word) :
    (∃t,notify p (trace p w) t) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [←all,reports]
  constructor
  · rintro ⟨_,k,_,g,h⟩
    exact ⟨_,k,rfl,g,h⟩
  rintro ⟨_,k,_,g,h⟩
  exact ⟨_,k,rfl,g,h⟩

theorem after {p : CTS.Program} {w : Word} {t : Nat} (h : notify p (trace p w) t) :
    ∃k u,opening p w k u ∧ line p w k=[] ∧
      time p (3*k+2)<t ∧ u+period p*Queue.skip (3*k) false<t ∧
      ∀i d,i≤3*k+2 → d<2^i → period p*d+1+time p i<t := by
  obtain ⟨k,rfl,r,b⟩ := h
  have e := (byCommand ..).mp b
  cases z : register p (trace p w) k with
  | none => contradiction
  | some c =>
    obtain ⟨u,o⟩ := (state z).2
    exact ⟨k,u,o,e,sampled p k,cleared o e,(readings p k).2⟩

end Rule30.TrackLyric.West.Station
