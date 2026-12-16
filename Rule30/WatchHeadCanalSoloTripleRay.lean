import Rule30.WatchHeadCanalSoloTripleClassify

/-! Two consecutive observations of the same speed-one ray have
a smaller truth table. Twelve functions are possible. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)

def pairIndex (x : Row) (j : Int) :=
  2*(x j).toNat+(Rule30.step x (j+1)).toNat

def rawIndex (u : Nat) :=
  2*(u.testBit 0).toNat+(localRule (u.testBit 0) (u.testBit 1) (u.testBit 2)).toNat

def expand (f : Nat) := Plan.Packed.pack (fun u => f.testBit (rawIndex u)) 8

def PairTest (x : Row) (j : Int) (f : Nat) (g : Row → Prop) :=
  ∀y,Same y x j → (g y ↔ f.testBit (pairIndex y j)=true)

theorem index (x : Row) (j : Int) : rawIndex (code x j)=pairIndex x j := by
  have h := triple x j
  rw [rawIndex,h 0 (by decide),h 1 (by decide),h 2 (by decide),
    pairIndex,Rule30.step,show j+1-1=j by omega,show j+1+1=j+2 by omega]
  simp

theorem compact (f : Nat) : expand f<256 := Plan.Packed.pack_lt _ _

theorem view (x : Row) (j : Int) (f : Nat) :
    (expand f).testBit (code x j)=f.testBit (pairIndex x j) := by
  simp [expand,Plan.Packed.pack_bit,short,index]

theorem reads (x : Row) (j : Int) (f : Nat) (g : Row → Prop) :
    PairTest x j f g ↔ Computes x j (expand f) g := by
  simp only [PairTest,Computes,view]

def supported (f : Nat) := f≠6 ∧ f≠7 ∧ f≠8 ∧ f≠9

theorem codes : ∀f : Fin 16,possible (expand f.val)=true ↔
    (f.val≠6 ∧ f.val≠7 ∧ f.val≠8 ∧ f.val≠9) := by decide +kernel

theorem moving (j : Int) (f : Nat) (l : f<16) :
    (∃x : Row,∃g : Row → Prop,West j g ∧ PairTest x j f g) ↔ supported f := by
  simp only [reads]
  exact (universalBound (compact f) j).trans (codes ⟨f,l⟩)

theorem stationary {j : Int} (h : 205≤j) (f : Nat) (l : f<16) :
    (∃x : Row,PairTest x j f Alarm) ↔ supported f := by
  simp only [reads]
  exact (localClock (compact f) h).trans (codes ⟨f,l⟩)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
