import Rule30.TrackSpoolWindow

/-! Intervene on only the four possible marks of the second Y
appendant. Every one of the sixteen assignments drives the same X
projection in all four frames. The last mark drives both the first
letter's occupancy and the separate phase bit. -/
namespace Rule30.TrackSpool.Window
open Packet
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

def setAt (x : Row) (j : Int) (v : Bool) (i : Int) := if i=j then v else x i
def markAt (w n : Nat) (v : Bool) := if w.testBit n=v then w else w ^^^ 2^n

theorem rewriteAt {x : Row} {j : Int} {n w : Nat} (h : Has x j n w) (k : Nat) (v : Bool) :
    Has (setAt x (j+k) v) j n (markAt w k v) := by
  intro i l
  rw [markAt,setAt,←h i l]
  by_cases p : k=i
  · subst i;rw [if_pos (show j+↑k=j+↑k from rfl)]
    cases q : w.testBit k <;> cases v <;> simp_all [Nat.testBit_xor,Nat.testBit_two_pow]
  rw [if_neg (show j+↑i≠j+↑k by omega)]
  split
  · rfl
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false p,Bool.xor_false]

def write (x : Row) (j : Int) (a b c d : Bool) :=
  setAt (setAt (setAt (setAt x (j-127) a) (j-177) b) (j-201) c) (j-336) d
def pack (u : Frame) (a b c d : Bool) :=
  markAt (markAt (markAt (markAt (data u) 234 a) 184 b) 160 c) 25 d
def changed (z : Int) (u : Frame) (a b c d : Bool) :=
  write (generated z u) (origin z u+367) a b c d
def replay (z : Int) (u : Frame) (a b c d : Bool) := run (changed z u a b c d) 8
def xSites (x : Row) (j : Int) :=
  (x (j+2),x (j-2),x (j-52),x (j-80),x (j-211),x (j-215))

theorem alter (x : Row) (j : Int) (a b c d : Bool) :
    ySites (write x j a b c d) j=(x (j-361),a,b,c,d) := by
  simp [ySites,write,setAt]

theorem record (z : Int) (u : Frame) (a b c d : Bool) :
    Has (changed z u a b c d) (origin z u+367-361) 362 (pack u a b c d) := by
  have h := rewriteAt (rewriteAt (rewriteAt (rewriteAt (stored z u) 234 a) 184 b) 160 c) 25 d
  rw [show origin z u+367-361+↑(234:Nat)=origin z u+367-127 by omega,
    show origin z u+367-361+↑(184:Nat)=origin z u+367-177 by omega,
    show origin z u+367-361+↑(160:Nat)=origin z u+367-201 by omega,
    show origin z u+367-361+↑(25:Nat)=origin z u+367-336 by omega] at h
  exact h

def check (w : Nat) :=
  (w.testBit 238,w.testBit 234,w.testBit 184,w.testBit 156,w.testBit 25,w.testBit 21)

theorem transfer (u : Frame) (a b c d : Bool) :
    check (evolve (pack u a b c d) 8)=(false,a,b,c,d,d) := by
  cases u <;> decide +revert +kernel

theorem feedback (z : Int) (u : Frame) (a b c d : Bool) :
    xSites (replay z u a b c d) (origin z u+250)=(false,a,b,c,d,d) := by
  have h := (record z u a b c d).after (m:=346) 8 (by decide)
  rw [←transfer u a b c d,check,h 238 (by decide),h 234 (by decide),h 184 (by decide),
    h 156 (by decide),h 25 (by decide),h 21 (by decide),xSites,replay]
  rw [show origin z u+367-361+↑(8:Nat)+↑(238:Nat)=origin z u+250+2 by omega,
    show origin z u+367-361+↑(8:Nat)+↑(234:Nat)=origin z u+250-2 by omega,
    show origin z u+367-361+↑(8:Nat)+↑(184:Nat)=origin z u+250-52 by omega,
    show origin z u+367-361+↑(8:Nat)+↑(156:Nat)=origin z u+250-80 by omega,
    show origin z u+367-361+↑(8:Nat)+↑(25:Nat)=origin z u+250-211 by omega,
    show origin z u+367-361+↑(8:Nat)+↑(21:Nat)=origin z u+250-215 by omega]

theorem unchanged (z : Int) (u : Frame) :
    changed z u (high u) (high u) (high u) (extra u)=generated z u := by
  have h := generation z u
  simp only [ySites,Prod.mk.injEq] at h
  funext i
  rw [changed,write]
  simp only [setAt]
  split
  · rename_i p;rw [p,h.2.2.2.2]
  split
  · rename_i p;rw [p,h.2.2.2.1]
  split
  · rename_i p;rw [p,h.2.2.1]
  split
  · rename_i p;rw [p,h.2.1]
  rfl

theorem natural (z : Int) (u : Frame) :
    replay z u (high u) (high u) (high u) (extra u)=result z u := by
  rw [replay,unchanged,generated,←run_add];rfl

theorem received (z : Int) (u : Frame) :
    xSites (result z u) (origin z u+250)=(false,high u,high u,high u,extra u,extra u) := by
  rw [←natural,feedback]

end Rule30.TrackSpool.Window
