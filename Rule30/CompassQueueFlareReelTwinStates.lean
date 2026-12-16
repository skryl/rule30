import Rule30.CompassQueueFlareReelTwinTurn

/-! The same decoder handles both active tail sizes without a stored count or an externally chosen interpretation. Its result agrees with the source at every reachable command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}
open Latch (Pool Round)
variable {a b : Bool}

def pureAt (t : Nat) : Row := fun i => bit (38+i+39*↑t)
theorem clean (h : Pool f) (e : t%11=r) : trio (f t)=trio (pureAt r) := by
  have u (i : Int) (l : i≤117) : f t i=pureAt r i := by
    rw [h t i l,pureAt];exact same (by omega)
  rw [trio,u _ (by decide),u _ (by decide),u _ (by decide)]
  rfl

theorem open_states (h : Pool f) (k : Nat) :
    read f (pairTime k)=low [false,true,false,true] ∧
    read f (Latch.highAt f (pairTime k))=high [true,false,true] := by
  have q : pairTime k=Latch.start (1+2*k) := by unfold pairTime Latch.start;omega
  have e : Latch.highAt f (pairTime k)=pairTime k+1 := by
    rw [q,h.double_strobe];rfl
  rw [e]
  constructor
  · rw [read,decode,h (pairTime k) 2 (by decide),same (j:=40+39*6) (by unfold pairTime;omega),
      show bit (40+39*6)=true by decide,Bool.not_true,Bool.and_false,tag,
      clean h (r:=6) (by unfold pairTime;omega),clean h (r:=5) (by unfold pairTime;omega),
      clean h (r:=4) (by unfold pairTime;omega)]
    rfl
  rw [read,decode,h (pairTime k+1) 2 (by decide),same (j:=40+39*7) (by unfold pairTime;omega),
    show bit (40+39*7)=true by decide,Bool.not_true,Bool.and_false,tag,
    clean h (r:=7) (by unfold pairTime;omega),clean h (r:=6) (by unfold pairTime;omega),
    clean h (r:=5) (by unfold pairTime;omega)]
  rfl

theorem live_states (h : true ∈ [a,b]) (k : Nat) :
    let f := lane a b
    let w := live ([a,b].count true)
    read f (pairTime k)=low w ∧ read f (Latch.highAt f (pairTime k))=high w.tail := by
  cases a <;> cases b
  · simp at h
  · exact single_states (by decide : false≠true) k
  · exact single_states (by decide : true≠false) k
  exact open_states both k

theorem physical (l : allowed [a,b] j) : inspect (lane a b) j=source [a,b] j := by
  by_cases e : j<8
  · exact (first _ _ e).1
  by_cases g : j=8
  · subst j
    have u : source [a,b] 8=low (live ([a,b].count true)) := surviving _
    rw [inspect,show stamp (lane a b) 8=17 by rfl,eight,u]
  have h := l.resolve_left (by simp;omega)
  have d : 2*[a,b].length≤j/2 := by simp;omega
  rw [inspect,stamp,if_neg e,unpack l,view,final d,stable d]
  by_cases p : j%2=0
  · rw [if_pos p,if_pos p];exact (live_states h _).1
  rw [if_neg p,if_neg p];exact (live_states h _).2

theorem initial (a b : Bool) :
    decode (code.row (init a b)) (run (code.row (init a b)) 1) (run (code.row (init a b)) 2)=
    CTS.initial program (init a b) := by
  rw [encoded]
  exact (first a b (j:=0) (by decide)).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin
