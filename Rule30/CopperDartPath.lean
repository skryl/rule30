import Rule30.CopperDartRead

/-! The first tap travels west, the second follows its rank east. Even at the
maximum gap, the packet is emitted strictly before the next source command. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Duo (active negative)
open Flag (program detected)
open Fuse (input stage count pass extraSteps stop epoch strobe current record payload)
set_option maxRecDepth 4096
variable (sync : Bool) (n : Nat) (a b : Bool)

def delay := flight ((layout sync n b).g a)
def emitted := tick sync n b+delay sync n a b+latency ((layout sync n b).g a)

theorem across (u : Bool) (t : Nat) (l : t≤delay sync n a b) :
    let x := (layout sync n b).takeoff a b u
    run x t (address sync n a b-↑t)=u ∧ run x t (second sync n a b+↑t)=(!b) := by
  let s := layout sync n b
  dsimp only
  rw [address,second,Socket.departureAt,Copper.translate,Copper.translate]
  have h : s.base a+(s.upper a-↑t)=0-↑t := by unfold Socket.upper;omega
  have g : s.base a+(s.lower a+↑t)=0-↑(distance s.c a)+↑t := by
    unfold Socket.lower Socket.upper Socket.g;omega
  rw [h,g]
  exact ⟨upperPin s.c a b u t l,lowerPin s.c a b u t l⟩

theorem trail (t : Nat) (l : t≤delay sync n a b) :
    let x := run (seed sync n a b) (tick sync n b+t)
    let c := sender sync n a b
    let v := tick sync n b
    x (c.tap (count n+1)+↑v-↑t)=a ∧ x (c.tap (count n+2)+↑v+↑t)=(!b) := by
  have u := across sync n a b a t l
  have z : (layout sync n b).takeoff a b a=run (seed sync n a b) (tick sync n b) := by
    rw [Socket.departureAt,ordinary]
    exact ((layout sync n b).installed a b).symm
  dsimp only at u ⊢
  rw [z,←run_add] at u
  rwa [(ranks sync n a b).1,(ranks sync n a b).2]

theorem packet (p : active a b) :
    let s := layout sync n b
    let x := seed sync n a b
    let d := (41:Int)*↑(links sync n)
    trace (run x (tick sync n b+delay sync n a b)) d 2 (latency (s.g a)) ∧
      Queue.Tower.Sentry.Canal.Pulse (run x (emitted sync n a b)) d := by
  let s := layout sync n b
  obtain ⟨u,v⟩ := send (s.mounted a b) (s.positive a) p
  rw [←run_add] at v
  exact ⟨u,v⟩

theorem sourceTime : emitted sync n a b<time sync n a b (count n+1) := by
  let k := count n
  have p := (advance sync n a b k (Fuse.lives n a b k (Or.inr (Nat.le_refl _))))
  obtain ⟨w,z⟩ := Fuse.generatedPair n a b
  obtain ⟨_,f,t,_,mv,d,_⟩ := p
  rw [show current n a b k=Flag.cfg 1 (payload n a b) from Fuse.generated n a b] at f
  rw [z] at f
  have e : t=Queue.Binary.cost program k a (b::w) := by
    apply Eq.symm
    apply (mv _).mp
    refine ⟨k,a,b::w,f,?_⟩
    rw [←show Queue.Fast.shape program=Flag.shape by decide]
    exact (Queue.Binary.duration _ (table sync n a b) ..).symm
  have q : 2^k≤t := by rw [e,Queue.Binary.cost,Queue.Binary.pop];split <;> omega
  have q₁ := Nat.mul_le_mul_left (stride sync n b) q
  have q₂ := Nat.mul_le_mul_right (2^k) (minimum sync n b)
  have q₃ := Nat.two_pow_pos k
  have j : delay sync n a b≤2*(128*2^(k+1)) := by
    have y : (layout sync n b).g a≤4*(128*2^(k+1)) := (range (sample k) a).2
    unfold delay flight;omega
  rw [Nat.pow_succ] at j
  change strobe n a b (count n)+t=strobe n a b (count n+1) at d
  rw [emitted,←launched sync n a b,time,time,←d,Nat.mul_add]
  unfold latency;split <;> omega

end Rule30.Copper.Dart
