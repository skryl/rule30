import Rule30.WatchHeadCanalFit

/-! A twelve-bit receiver field accepts two distinct ways to suppress
a launch. Every higher continuation is free at contact. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Packet
variable {x : Row} {b : Int}

private def block : Nat → Stage → List Stage → Bool
  | t,d,[] => decide (11≤d.width) && d.free.all (fun v => sleeps t (d.val v))
  | t,d,e::es => d.valid e t && block (t+1) e es

private theorem dark {d : Stage} {ds : List Stage} {t : Nat} (h : Lower x b t)
    (p : d.holds x b) (q : block t d ds=true) : Off x b := by
  induction ds generalizing x t d with
  | nil =>
    obtain ⟨y,hy,u⟩ := p
    rw [block,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
    have k := q.2 y hy
    rw [sleeps,decide_eq_true_eq] at k
    apply Locked.forever (t:=t)
    refine ⟨h,d.val y%2^11,k,?_⟩
    intro i hi
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
    exact u i (by omega)
  | cons e es ih =>
    rw [block,Bool.and_eq_true] at q
    obtain ⟨a,f,k⟩ := Stage.advance h p q.1
    have w : trace x b t 1 := by
      exact ⟨fun i hi => by rw [show i=0 by omega];exact ⟨h,a⟩,f⟩
    exact w.off (ih f k q.2)

private def send : Stage := ⟨18,0x23800,[40]⟩
private def sendPath : List Stage :=
  [⟨18,0x34c00,[45]⟩,
   ⟨18,0x17601,[36]⟩,
   ⟨18,0x31302,[62]⟩,
   ⟨18,0x1bd87,[2]⟩,
   ⟨18,0x284c8,[7,39]⟩,
   ⟨18,0x2cf7c,[8,40,56]⟩,
   ⟨18,0x27107,[13,29,45,61]⟩,
   ⟨18,0x39b88,[4,20,36,52]⟩,
   ⟨18,0xe8dd,[15,23,47,55,63]⟩,
   ⟨18,0x32d44,[1,17,33,49]⟩,
   ⟨18,0x1e56e,[2,26,34,50,58]⟩,
   ⟨18,0x23d23,[7,11,31,39,43,55]⟩,
   ⟨18,0x345f4,[0,8,16,24,32,40,56]⟩,
   ⟨18,0x16c16,[1,13,25,29,33,45,49,57,61]⟩,
   ⟨18,0x12632,[3,5,15,21,27,35,37,47,51,53]⟩,
   ⟨18,0x1fb5e,[5,9,13,17,21,29,33,37,41,45,49,53,61]⟩,
   ⟨18,0x943,[5,13,21,27,31,37,45,47,51,53,59,61,63]⟩,
   ⟨18,0x21f64,[1,5,9,13,21,29,33,37,41,45,53,61]⟩,
   ⟨18,0x3213e,[2,4,12,20,30,34,36,44,46,50,52,60,62]⟩,
   ⟨18,0x1f3c2,[2,6,7,15,23,30,34,38,39,47,54,55,63]⟩,
   ⟨17,0x1c66,[2,7,15,18,23,34,39,47,50,55]⟩,
   ⟨16,0x26ba,[3,14,19,35,46,51,62]⟩,
   ⟨15,0x7a8a,[6,11,38,43,59]⟩,
   ⟨15,0xadb,[8,10,24,40,42,56,58]⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem sendPass : check 0 send sendPath=true := by decide +kernel

private def offStage : Stage := ⟨18,0x22800,[40]⟩
private def cutPath : List Stage :=
  [⟨18,0x36c00,[45]⟩,
   ⟨18,0x12601,[36]⟩,
   ⟨18,0x3fb02,[62]⟩,
   ⟨18,0x987,[2]⟩,
   ⟨18,0x1ec8,[7,39]⟩,
   ⟨18,0x2227c,[9,41,57]⟩,
   ⟨18,0x37787,[14,30,46,62]⟩,
   ⟨18,0x110c8,[2,18,34,50]⟩,
   ⟨18,0x3b97d,[7,31,39,55,63]⟩,
   ⟨18,0x8f04,[0,8,16,32,40,56]⟩,
   ⟨18,0x1d18e,[0,12,24,28,32,44,48,56,60]⟩,
   ⟨18,0x25ad3,[0,6,12,22,24,32,38,44,48,54]⟩,
   ⟨18,0x3ca5c,[1,10,13,18,23,25,33,39,42,45,49,50,55,58]⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem cutPass : block 0 offStage cutPath=true := by decide +kernel

private def miss : Stage := ⟨18,0x3e800,[40]⟩
private def missPath : List Stage :=
  [⟨18,0x2c00,[45]⟩,
   ⟨18,0x26601,[37]⟩,
   ⟨18,0x3bb02,[60]⟩,
   ⟨18,0x8987,[7]⟩,
   ⟨18,0x3dec8,[9,41]⟩,
   ⟨18,0x427c,[30,46,62]⟩,
   ⟨18,0xe787,[3,35]⟩,
   ⟨18,0x338c8,[5,37,53]⟩,
   ⟨18,0x1cd7d,[12,20,44,60]⟩,
   ⟨18,0x27504,[6,22,38,54]⟩,
   ⟨18,0x3958e,[10,18,42,50,58]⟩,
   ⟨18,0xf4d3,[10,26,30,42,58,62]⟩,
   ⟨18,0x1175c,[3,11,27,35,43,59]⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem missPass : block 0 miss missPath=true := by decide +kernel

private def late : Stage := ⟨18,0xc800,[42]⟩
private def latePath : List Stage :=
  [⟨18,0x17c00,[43]⟩,
   ⟨18,0x10601,[41]⟩,
   ⟨18,0x18b02,[47]⟩,
   ⟨18,0xd987,[33]⟩,
   ⟨18,0x34ec8,[51]⟩,
   ⟨18,0x1727c,[28]⟩,
   ⟨18,0x31f87,[6,38]⟩,
   ⟨18,0x1a0c8,[10,42,58]⟩,
   ⟨18,0x2b17d,[11,27,43,59]⟩,
   ⟨18,0x29b04,[8,24,40,56]⟩,
   ⟨18,0x2e98e,[13,29,45,61]⟩,
   ⟨18,0x22ed3,[4,20,36,52]⟩,
   ⟨18,0x3625c,[15,23,47,55,63]⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem latePass : block 0 late latePath=true := by decide +kernel

def Gate (x : Row) (b : Int) (z : Nat) :=
  Lower x b 0 ∧ Has x (b+1) 12 0x800 ∧ Has x (b+13) 12 z

private theorem pack {z : Nat} (h : Gate x b z) : Has x (b+1) 24 (2^12*z+0x800) := by
  intro i hi
  rw [Nat.testBit_two_pow_mul_add _ (by decide)]
  split
  · exact h.2.1 i (by omega)
  rw [show b+1+↑i=b+13+↑(i-12:Nat) by omega]
  exact h.2.2 _ (by omega)

theorem Gate.dispatch (h : Gate x b 0xa23) (n : Nat) :
    First x (b-41*↑n) (24+129*n) ∧ Pulse (run x (24+129*n)) (b-41*↑n) := by
  have a := verified h.1 (show send.holds x b from ⟨40,by decide,pack h⟩) sendPass
  exact deliver a.1 ⟨a.1.2.phase (by decide),a.2⟩ n

theorem Gate.sleep (h : Gate x b 0xa3e) : Off x b :=
  dark h.1 (show miss.holds x b from ⟨40,by decide,pack h⟩) missPass

theorem Gate.delayed (h : Gate x b 0xa8c) : Off x b :=
  dark h.1 (show late.holds x b from ⟨42,by decide,pack h⟩) latePass

theorem Gate.cut (h : Gate x b 0xa23) : Off (trial x (b+13) false) b := by
  have u : Gate (trial x (b+13) false) b 0xa22 := by
    refine ⟨?_,?_,?_⟩
    · intro i
      rw [trial,if_neg (by omega),h.1]
    · intro i l
      rw [trial,if_neg (by omega)]
      exact h.2.1 i l
    intro i l
    by_cases z : i=0
    · rw [z,Int.natCast_zero,Int.add_zero,trial,if_pos rfl];decide
    rw [trial,if_neg (by omega),←h.2.2 _ l]
    symm
    exact (by decide +kernel : ∀ i : Fin 12, i.val≠0 →
      (0xa23:Nat).testBit i.val=(0xa22:Nat).testBit i.val) ⟨i,l⟩ z
  exact dark u.1 (show offStage.holds (trial x (b+13) false) b from ⟨40,by decide,pack u⟩) cutPass

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
