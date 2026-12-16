import Rule30.CanalBallotScreenPath
import Rule30.CanalBallotGateTag

/-! The ordinary positive board and the three displays affected by
the shrinking guard. Every positive diagnostic history also reaches
the same 44-site aperture. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Screen

open Packet
open Poll (post)
open Meter.Thirteen
set_option Elab.async false

variable {x z : Row} {y : Nat → Row} {b j : Int} {s i k w t n : Nat} {a c u v : Bool}

theorem Seen.agree {r : Nat} (p : Seen x b t w r) (q : Seen z b t w r)
    (l : j≤b+↑w) : x j=z j := by
  by_cases g : j≤b
  · obtain ⟨m,rfl⟩ : ∃m : Nat,j=b-↑m := ⟨(b-j).toNat,by omega⟩
    rw [p.1,q.1]
  obtain ⟨m,rfl⟩ : ∃m : Nat,j=b+1+↑m := ⟨(j-b-1).toNat,by omega⟩
  have h : m<w := by omega
  exact (p.2 m h).symm.trans (q.2 m h)

theorem input (b : Int) : Seen (Gate.board b false true) b 11 85 initial := by
  have h := (Gate.ready b false true).start
  have k : ∀ i : Fin 85,(Gate.word false true).testBit i.val=initial.testBit i.val :=
    by decide +kernel
  refine ⟨?_,?_⟩
  · intro i
    rw [h _ (by omega),lower]
  intro i e
  exact ((h.read (j:=i) (by omega)).trans (k ⟨i,e⟩)).symm

theorem install (h : ∀i≤b+85, x i=Gate.board b false true i) :
    Seen x b 11 85 initial := by
  refine ⟨fun i => ?_,fun i l => ?_⟩
  · rw [h _ (by omega),(input b).1]
  rw [h _ (by omega)]
  exact (input b).2 i l

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4500000 in
private theorem converge : ∀ a c u v : Bool, Gate.result a c u v=true →
    let r := Gate.tail a c u v
    let z := Gate.advance 34 97 r
    Gate.toward 34 97 r z=true ∧ z%2^44=shared := by decide +kernel

theorem common (h : Gate.Input x b a c) (e : Gate.result a c u v=true) :
    Seen (Gate.path x b u v 120) b 131 44 shared := by
  obtain ⟨p,q⟩ := converge a c u v e
  obtain ⟨g,r⟩ := (h.tail u v).play p (by decide)
  rw [show 120=86+34 by decide,Gate.after]
  refine ⟨g.2,fun i l => ?_⟩
  rw [←q,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,r.read (by omega)]

theorem Keep.replay (h : Keep y s k b) (p : ∀i≤b,y s i=x i)
    (e : t≤k) (l : j+↑t≤b) : y (s+t) j=run x t j := by
  induction t generalizing j with
  | zero => exact p _ (by omega)
  | succ t ih =>
    rw [←Nat.add_assoc,h _ (by omega) _ (by omega),run,Rule30.step,Rule30.step,
      ih (by omega) (by omega),ih (by omega) (by omega),ih (by omega) (by omega)]

theorem boot (h : Seen (y 0) (post n) 11 85 initial) (p : Protected y (post n))
    (l : k<8) :
    Gate.Tag.read n y k=(Cycle.current (true,true) k).tape := by
  have r : ∀i≤post n+85,y 0 i=Gate.board (post n) false true i :=
    fun _ g => h.agree (input _) g
  have z := Gate.Tag.prefixRead (Gate.ready (post n) false true) false false l
  rw [Gate.genuine] at z
  have eq : Gate.Tag.window (y k) (post n)=
      Gate.Tag.window (run (Gate.board (post n) false true) k) (post n) := by
    funext i
    have g := p.1.replay r (t:=k) (j:=post n+1+↑(49+i.val:Nat)) (by omega) (by omega)
    rw [Nat.zero_add] at g
    exact g
  simp only [Gate.Tag.read,Gate.Tag.tape,Gate.Tag.time,if_pos l] at z ⊢
  rw [eq]
  exact z

theorem commands (h : Seen (y 0) (post n) 11 85 initial) (p : Protected y (post n)) :
    Gate.Tag.read n y 8=Cycle.pair ∧ Gate.Tag.read n y 9=Cycle.solo := by
  obtain ⟨r,g,_⟩ := phase h p
  let d := post n
  have z (i : Nat) (l : i<67) : y 63 (d+1+↑i)=first.testBit i := (r.2 _ l).symm
  have f (i : Nat) (l : i<56) : y 86 (d+1+↑i)=second.testBit i := (g.2 _ l).symm
  change Gate.Tag.eighth (y 63) d=Cycle.pair ∧ Gate.Tag.ninth (y 86) d=Cycle.solo
  rw [Gate.Tag.eighth,Gate.Tag.ninth,show d+50=d+1+↑(49:Nat) by omega,z _ (by decide),
    show d+49=d+1+↑(48:Nat) by omega,z _ (by decide),
    show d+47=d+1+↑(46:Nat) by omega,z _ (by decide),
    show d+44=d+1+↑(43:Nat) by omega,f _ (by decide),
    show d+43=d+1+↑(42:Nat) by omega,f _ (by decide),
    show d+40=d+1+↑(39:Nat) by omega,f _ (by decide)]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Screen
