import Rule30.TagRelayApexLane
import Rule30.TagRelayApexPath

/-! Every certified six-bit trace determines each earlier prefix as well. This permits vertical samples in the middle of a checked flight. -/
namespace Rule30.TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Plan.Packed (join update ones)
open Rule30.Packet (Has evolve loss)
open Ruler (frame)
open Fir (view)
open Rotor.Front.Pair.Compass (stock bit)
open Sixteen.Ending (check)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 240000000

def room : Nat → Nat → Nat → Nat
  | 0,n,_ => n
  | t+1,n,c => room t (n-2+(c &&& 7)) (c >>> 67)

variable {t r n a m c width goal : Nat} {x : Row} {i : Nibble}

theorem shorter (ok : check width goal t n a m c=true) (l : r≤t) :
    check (room r n c) (evolve a r) r n a m c=true := by
  induction r generalizing t n a m c with
  | zero => simp [check,room,evolve,Packet.agree]
  | succ r ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [check,Bool.and_eq_true] at ok
      rw [check,Bool.and_eq_true,room,evolve]
      exact ⟨ok.1,ih ok.2 (by omega)⟩

theorem sight (h : Trigger x i)
    (ok : check width goal t 3464 (packed i) 18446744073709551615 c=true)
    (l : r≤t) (p : 2825-r<room r 3464 c) (d : r≤2825) :
    run x r (-239)=(evolve (packed i) r).testBit (2825-r) := by
  have a : Has (view x (-3064)) 0 3464 (packed i) := by
    intro j u
    simpa [view] using h.has j u
  have z := ((Sixteen.Ending.begin a).advance (shorter ok l)).1 (2825-r) p
  rw [z,frame,Fir.view_run,view]
  congr 1;omega

def safe : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => true
  | k+1,j,n,c => decide (j<n) && safe k (j-1) (n-2+(c &&& 7)) (c >>> 67)

theorem bounds {j : Nat} (g : safe t j n c=true) (h : r<t) : j-r<room r n c := by
  induction r generalizing t j n c with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      rw [safe,Bool.and_eq_true,decide_eq_true_eq] at g
      exact g.1
  | succ r ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [safe,Bool.and_eq_true] at g
      rw [room,show j-(r+1)=j-1-r by omega]
      exact ih g.2 (by omega)


end Rule30.TagRelay.Apex
