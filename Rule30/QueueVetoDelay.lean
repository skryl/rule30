import Rule30.QueueVetoSecond
import Rule30.QueueVetoRoute
import Rule30.CanalAncestryDepth

/-! After the phase-12 contact, a receiver 41 cells west cannot
fire for another 115 ticks. The final 68 ticks check both values
of every unseen eastern bit, independently at each tick. -/
namespace Rule30.QueueVeto.Speed
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Contact
variable {x : Row} {b : Int} {a t u : Nat}

def origin : Stage := ⟨12,0xa38,[26,58]⟩
def path : List Stage :=
  [⟨12,0xb4d,[10,42]⟩,
   ⟨12,0x974,[26,42,58]⟩,
   ⟨12,0xf16,[10,42]⟩,
   ⟨12,0x1b3,[26,42,58]⟩,
   ⟨12,0x29c,[11,43]⟩,
   ⟨12,0xee6,[25,41,57]⟩,
   ⟨12,0x23a,[14,46]⟩,
   ⟨12,0x74a,[19,35,51]⟩,
   ⟨12,0x17b,[29,53,61]⟩,
   ⟨12,0xb08,[5,21,37]⟩,
   ⟨12,0x99c,[12,20,44,52,60]⟩,
   ⟨12,0xee7,[7,23,39,55]⟩,
   ⟨12,0x238,[8,16,40,48,56]⟩,
   ⟨11,0x74d,[24,48,56]⟩,
   ⟨10,0x174,[26,50]⟩,
   ⟨9,0x116,[23,63]⟩,
   ⟨9,0x1b3,[0,16,48]⟩,
   ⟨9,0x9c,[1,25,33,57]⟩,
   ⟨8,0xe6,[6,30,38]⟩,
   ⟨8,0x3a,[2,10,34,42,58]⟩,
   ⟨7,0x4a,[14,22,46,54]⟩,
   ⟨7,0x7b,[18,34,50]⟩,
   ⟨7,0x8,[30,54,62]⟩,
   ⟨7,0x1c,[3,19,35]⟩,
   ⟨7,0x67,[5,29,37,53,61]⟩,
   ⟨7,0x38,[4,12,20,36,44,60]⟩,
   ⟨7,0x4d,[6,14,22,38,46,54,62]⟩,
   ⟨7,0x74,[2,10,18,34,42,50,58]⟩,
   ⟨6,0x16,[12,20,44,52,60]⟩,
   ⟨6,0x33,[6,22,38,54]⟩,
   ⟨6,0x1c,[10,18,42,50,58]⟩,
   ⟨5,0x6,[23,55,63]⟩,
   ⟨5,0x1a,[1,17,49]⟩,
   ⟨5,0xa,[2,26,34,58]⟩,
   ⟨4,0xb,[15,23,47]⟩,
   ⟨4,0x8,[16,32,48]⟩,
   ⟨4,0xc,[25,49,57]⟩,
   ⟨3,0x7,[28,52]⟩,
   ⟨3,0x0,[7,23,39]⟩,
   ⟨3,0x5,[9,17,41,49,57]⟩,
   ⟨2,0x0,[29,53,61]⟩,
   ⟨2,0x2,[5,21,37]⟩,
   ⟨2,0x3,[12,20,44,52,60]⟩,
   ⟨2,0x0,[7,23,39,55]⟩,
   ⟨2,0x2,[9,17,41,49,57]⟩,
   ⟨1,0x0,[29,53,61]⟩,
   ⟨1,0x0,[5,21,37]⟩,
   ⟨1,0x1,[13,21,45,53,61]⟩,
   ⟨1,0x0,[4,20,36,52]⟩,
   ⟨1,0x0,[14,22,46,54,62]⟩,
   ⟨1,0x1,[3,19,35,51]⟩,
   ⟨1,0x0,[4,28,36,52,60]⟩,
   ⟨1,0x1,[6,14,22,38,46,62]⟩,
   ⟨1,0x0,[2,10,18,34,42,50,58]⟩,
   ⟨0,0x0,[14,22,46,54,62]⟩,
   ⟨0,0x0,[3,19,35,51]⟩,
   ⟨0,0x0,[4,28,36,52,60]⟩,
   ⟨0,0x0,[6,14,22,38,46,62]⟩,
   ⟨0,0x0,[2,10,18,34,42,50,58]⟩,
   ⟨0,0x0,[6,10,26,30,38,42,54,58,62]⟩,
   ⟨0,0x0,[3,11,19,27,35,43,59]⟩,
   ⟨0,0x0,[4,8,24,28,36,40,52,56,60]⟩,
   ⟨0,0x0,[6,12,14,22,28,38,44,46,60,62]⟩,
   ⟨0,0x0,[2,7,10,18,23,34,39,42,50,55,58]⟩,
   ⟨0,0x0,[6,8,10,16,26,30,38,40,42,48,54,56,58,62]⟩,
   ⟨0,0x0,[2,10,13,18,25,26,29,34,42,45,57,58,61]⟩,
   ⟨0,0x0,[4,6,10,14,20,26,30,36,38,42,46,52,54,58,62]⟩,
   ⟨0,0x0,[3,11,14,19,22,27,35,43,46,51,54,59,62]⟩]

private theorem checked : Relay.route 0 0 8 origin path=true := by decide +kernel

theorem front (h : Way x b) :
    Lower (run x 47) (b-41) 8 ∧ Has (run x 47) (b-41+1) 17 0x1aa38 := by
  obtain ⟨w,k⟩ := release h
  constructor
  · intro i
    rw [show b-41-↑i=b-↑(i+41:Nat) by omega,w _ (by omega),ground,skew]
    rfl
  intro i hi
  by_cases l : i<14
  · have bits : ∀ j : Fin 14, (0x1aa38:Nat).testBit j.val=ground 7 (40-j.val) := by
      decide +kernel
    rw [show b-41+1+↑i=b-↑(40-i:Nat) by omega,w _ (by omega)]
    exact bits ⟨i,l⟩
  obtain ⟨j,rfl⟩ : ∃j,i=14+j := ⟨i-14,by omega⟩
  have bits : ∀ j : Fin 3,(0x1aa38:Nat).testBit (14+j.val)=(6:Nat).testBit j.val := by
    decide
  rw [show b-41+1+↑(14+j:Nat)=b-26+↑j by omega,←k j (by omega)]
  exact bits ⟨j,by omega⟩

theorem wait (h : Way x b) : trace (run x 47) (b-41) 8 68 := by
  obtain ⟨u,v⟩ := front h
  have q : origin.holds (run x 47) (b-41) := Relay.extend v (by decide) (by decide +kernel)
  exact (Relay.travel u q checked).1

private theorem clear {m : Nat} (h : West x b a m) (l : m≤40) : ¬hit x (b-41) := by
  rintro ⟨p,q⟩
  apply (lower b a 0).behind
  rw [hit,show b-41+1=b-↑(40:Nat) by omega,show b-41=b-↑(41:Nat) by omega,
    lower,lower,←h 41 (by omega),←h 40 l]
  rw [show b-41+1=b-↑(40:Nat) by omega] at q
  exact ⟨p,q⟩

theorem gap (h : Lower x b a) (f : First x b t) (j : Nat) (l : j<t+lagAt x b a t+115) :
    ¬hit (run x j) (b-41) := by
  have y := forward h f
  have m := timing h f
  generalize e : t+lagAt x b a t=k at y m l
  by_cases s : j<k
  · exact clear (preserved (t:=j) h (fun i v => m.2 i (by omega))) (by omega)
  by_cases r : j<k+47
  · rw [show j=k+(j-k) by omega,run_add]
    exact clear (still y _ (by omega)) (by omega)
  rw [show j=k+47+(j-(k+47)) by omega,run_add x (k+47),run_add x k]
  exact ((wait y).1 _ (by omega)).2

theorem link (h : Lower x b a) (f : First x b t) (g : First x (b-41) u) :
    ∃ k, u=t+lagAt x b a t+115+13*k := by
  have ge : t+lagAt x b a t+115≤u := Nat.le_of_not_lt fun k => gap h f u k g.1
  have z := (Ancestry.synchronizes h.west g (by omega)).1
  have q := synchronized h f
  exact ⟨(u-(t+lagAt x b a t+115))/13,by omega⟩

end Rule30.QueueVeto.Speed
