import Rule30.WatchHeadCanalFit

/-! A Canal receiver with no constraints on the sites above
its input bit. The incoming bit is site b+33. -/
namespace Rule30.ForwardLoom.Funnel
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal
open Packet

def stock : Nat := 0x7b1115bc
def key (v : Bool) := stock+2^32*v.toNat

def Gate (x : Row) (b : Int) :=
  Lower x b 6 ∧ Has x (b+1) 32 stock

def Input (x : Row) (b : Int) (v : Bool) :=
  Lower x b 6 ∧ Has x (b+1) 33 (key v)

variable {x : Row} {b : Int} {v : Bool}

theorem Gate.read (h : Gate x b) (r : x (b+33)=v) : Input x b v := by
  refine ⟨h.1,?_⟩
  intro i l
  rw [key,Nat.add_comm,Nat.testBit_two_pow_mul_add _ (by decide : stock<2^32)]
  split
  · exact h.2 _ (by omega)
  rw [show i=32 by omega,show b+1+↑(32:Nat)=b+33 by omega,r]
  cases v <;> decide

theorem Gate.free {y : Row} (h : Gate x b) (e : ∀i≤b+32,y i=x i) :
    Gate y b := by
  constructor
  · intro i
    rw [e _ (by omega),h.1]
  intro i l
  rw [e _ (by omega)]
  exact h.2 i l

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

private def high : Stage := ⟨27,0x31115bc,[47]⟩
private def highPath : List Stage :=
  [⟨27,0x1bbb487,[33]⟩,
   ⟨27,0x68897c8,[51]⟩,
   ⟨27,0x2ddf07d,[28]⟩,
   ⟨27,0x6441884,[6,38]⟩,
   ⟨27,0x3ee2dce,[10,42,58]⟩,
   ⟨27,0x4236473,[11,27,43,59]⟩,
   ⟨27,0x6753e9c,[8,24,40,56]⟩,
   ⟨27,0x395c2e6,[13,29,45,61]⟩,
   ⟨27,0xf4663a,[5,21,37,53]⟩,
   ⟨27,0x516bb4a,[13,21,45,53,61]⟩,
   ⟨27,0x5b2897b,[4,20,36,52]⟩,
   ⟨27,0x49edf08,[15,23,47,55,63]⟩,
   ⟨27,0x7e2419c,[0,16,32,48]⟩,
   ⟨27,0x37e2e7,[1,25,33,49,57]⟩,
   ⟨27,0x4503638,[3,15,27,35,47,51]⟩,
   ⟨27,0x6d8534d,[4,8,16,28,32,36,40,48,52]⟩,
   ⟨27,0x24cdd74,[7,15,23,25,29,39,45,47,49,57,61,63]⟩,
   ⟨27,0x3f74516,[1,5,9,15,17,27,33,37,41,47,49,57]⟩,
   ⟨27,0x116db3,[3,9,13,15,17,27,31,33,35,41,45,47,49,51,59,61,63]⟩,
   ⟨27,0x43b249c,[1,5,9,17,21,27,29,31,33,37,41,47,49,51,53,59,63]⟩,
   ⟨27,0x649ffe6,[0,2,4,8,12,20,26,28,30,32,34,36,40,44,46,50,52,58,60,62]⟩,
   ⟨27,0x3fe003a,[1,2,6,7,10,15,23,29,30,33,34,38,39,42,45,47,49,54,55,61,63]⟩,
   ⟨26,0x3004a,[2,6,7,10,15,18,23,34,38,39,47,50,54,55]⟩,
   ⟨25,0x580fb,[3,14,19,22,35,38,46,51,54,62]⟩,
   ⟨24,0xcc108,[6,11,38,43,54,59]⟩,
   ⟨23,0x17639c,[19,22,38,51,54]⟩,
   ⟨22,0x3134e7,[38,54,59]⟩,
   ⟨22,0x1bd738,[8,18,58]⟩,
   ⟨22,0x2851cd,[11,28,31,60,63]⟩,
   ⟨22,0x2cda74,[0,7,24,32,39,56]⟩,
   ⟨22,0x274b96,[1,8,13,33,40,45,49,56]⟩,
   ⟨22,0x3978f3,[2,13,20,26,29,34,36,45,50,52,61]⟩,
   ⟨22,0xf0d1c,[4,6,10,20,23,30,36,38,42,52,54,55,63]⟩,
   ⟨21,0x1195a6,[3,6,22,28,35,38,44,54,60]⟩,
   ⟨21,0x1af4ba,[4,7,10,18,36,39,42,50,52,58]⟩,
   ⟨21,0xa178a,[8,10,15,23,26,30,40,42,47,56,58,62,63]⟩,
   ⟨20,0xb30db,[2,7,23,25,34,55,57]⟩,
   ⟨20,0x9d948,[6,8,14,16,38,40,46,48,54]⟩,
   ⟨20,0xe4f7c,[10,18,25,29,34,42,45,50,57,58,61]⟩,
   ⟨20,0x3f107,[4,10,14,26,30,36,42,46,54,58,62]⟩,
   ⟨20,0x41b88,[3,11,14,19,27,35,43,46,51,59,62]⟩,
   ⟨19,0x628dd,[7,10,18,39,42,50,58]⟩,
   ⟨19,0x36d44,[8,10,26,30,40,42,56,58,62]⟩,
   ⟨19,0x5256e,[3,11,12,27,28,35,43,44,59,60]⟩,
   ⟨19,0x5fd23,[4,7,8,23,24,36,39,40,52,55,56]⟩,
   ⟨19,0x405f4,[8,13,15,16,23,29,40,45,47,48,56,61,63]⟩,
   ⟨19,0x60c16,[0,4,13,16,20,25,29,32,36,45,48,52,57,61]⟩,
   ⟨19,0x31632,[1,4,14,15,20,23,25,33,36,46,47,49,52,55,57,63]⟩,
   ⟨18,0x1b35e,[2,6,7,29,30,34,38,39,45,54,61]⟩,
   ⟨17,0x9d43,[7,10,15,18,23,39,47,50,55]⟩,
   ⟨16,0xe564,[2,18,34,50,55,63]⟩,
   ⟨16,0x3d3e,[0,6,16,30,38,54,62]⟩,
   ⟨16,0x45c2,[0,3,11,19,24,32,35,43,56,59]⟩,
   ⟨15,0x6c66,[1,10,18,25,33,42,50,58]⟩,
   ⟨15,0x26ba,[2,10,14,26,30,34,42,46,50,58,62]⟩,
   ⟨15,0x7a8a,[3,7,11,19,27,31,35,39,43,51,55,59]⟩,
   ⟨15,0xadb,[0,4,8,16,24,28,32,36,40,52,56,60]⟩]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem highPass : check 6 high highPath=true := by decide +kernel

private def low : Stage := ⟨27,0x31115bc,[15]⟩
private def lowPath : List Stage :=
  [⟨27,0x1bbb487,[17,49]⟩,
   ⟨27,0x68897c8,[27,59]⟩,
   ⟨27,0x2ddf07d,[8,40]⟩,
   ⟨27,0x6441884,[28,44,60]⟩,
   ⟨27,0x3ee2dce,[7,39]⟩,
   ⟨27,0x236473,[9,41,57]⟩,
   ⟨27,0x4753e9c,[15,31,47,63]⟩,
   ⟨27,0x695c2e6,[0,16,32,48]⟩,
   ⟨27,0x2f4663a,[1,25,33,49,57]⟩,
   ⟨27,0x216bb4a,[3,15,27,35,47,51]⟩,
   ⟨27,0x332897b,[5,9,17,29,33,37,41,49,53]⟩,
   ⟨27,0x1dedf08,[5,13,21,27,31,37,45,47,51,59,61,63]⟩,
   ⟨27,0x642419c,[1,5,9,13,21,29,33,37,41,45,53,61]⟩,
   ⟨27,0x3e7e2e7,[2,4,12,20,30,34,36,44,46,50,52,60,62]⟩,
   ⟨27,0x4383638,[3,6,7,14,22,31,35,38,39,46,54,55,62]⟩,
   ⟨27,0x64c534d,[0,2,4,8,10,16,18,32,34,36,40,42,50,52,56,58]⟩,
   ⟨27,0x3f6dd74,[1,6,10,13,15,23,25,26,29,30,33,38,42,45,47,49,54,57,58,61,62,63]⟩,
   ⟨26,0x124516,[2,6,7,10,23,30,34,38,39,42,54,55]⟩,
   ⟨25,0x3fedb3,[6,14,19,22,35,38,46,51,54]⟩,
   ⟨24,0x40249c,[6,22,38,43,54,59]⟩,
   ⟨23,0x607fe6,[18,23,39,55]⟩,
   ⟨23,0x30803a,[16,30,48,56,62]⟩,
   ⟨23,0x59c04a,[3,12,24,35,56]⟩,
   ⟨23,0x4e60fb,[4,13,23,36,45,52,55]⟩,
   ⟨23,0x73b108,[15,16,20,23,36,47,48,52,63]⟩,
   ⟨23,0x1c9b9c,[0,16,23,25,32,48,55,57,63]⟩,
   ⟨22,0x27e8e7,[0,3,31,32,35,48]⟩,
   ⟨22,0x382d38,[0,1,4,25,32,33,36,49,52]⟩,
   ⟨22,0xc65cd,[1,2,14,15,23,26,33,34,46,47,49,50,63]⟩,
   ⟨21,0x16bc74,[3,6,7,14,22,35,38,39,46,55,62]⟩,
   ⟨21,0x128696,[2,4,8,10,16,18,34,36,40,42,50,52,56,58]⟩,
   ⟨21,0x1ecaf3,[6,10,13,15,23,25,26,29,30,38,42,45,47,54,57,58,61,62,63]⟩,
   ⟨21,0x27a1c,[0,2,4,10,14,16,18,20,26,32,34,36,42,46,48,52,58]⟩,
   ⟨21,0x78b26,[0,7,11,14,19,22,24,27,31,32,35,39,43,46,48,51,54,55,56,59,62,63]⟩,
   ⟨20,0x8d9fa,[0,3,6,19,24,32,35,38,43,48,51,59]⟩]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem lowPass : block 6 low lowPath=true := by decide +kernel


theorem report (h : Input x b true) (n : Nat) :
    First x (b-41*↑n) (57+129*n) ∧ Pulse (run x (57+129*n)) (b-41*↑n) := by
  have a := verified h.1 (show high.holds x b from ⟨47,by decide,h.2⟩) highPass
  exact deliver a.1 ⟨a.1.2.phase (by decide),a.2⟩ n

theorem quiet (h : Input x b false) : Off x b :=
  dark h.1 (show low.holds x b from ⟨15,by decide,h.2⟩) lowPass

theorem verdict {n : Nat} (h : Gate x (site n)) :
    Watched.alarm.eventually x ↔ x (site n+33)=true := by
  cases e : x (site n+33) with
  | false => exact iff_of_false (absent (quiet (h.read e))) (by decide)
  | true => exact iff_of_true ⟨_,(fires (report (h.read e) n).1).1⟩ rfl

end Rule30.ForwardLoom.Funnel
