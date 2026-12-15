import Rule30.DoubleRelayWatchRead

/-!
The fast layout executes one Y instruction per Rule 30 tick.
A single cell before the final first-instruction test changes its
entire orbit to that of the other zero exit, with the same X input.
-/
namespace Rule30.Two.Feedback.Five.Watch.Layout
open Recurrent
open Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine

variable {c : Layout} (a : Nat) (q : Bool)

theorem invert : toggle (c.board a q 0) c.station=c.board a (!q) 0 := by
  funext j
  rw [toggle]
  unfold board
  rw [rawZero,rawZero,head,zero,Int.natCast_zero,Int.sub_zero]
  by_cases h : j=c.station
  · rw [if_pos h,h,Int.sub_self,gate,gate]
  rw [if_neg h,packet,packet,if_neg (by omega : j-c.station≠0),if_neg (by omega : j-c.station≠0)]

theorem lastBit (w : 0<c.width) : c.packet a q (-1)=false := by
  obtain ⟨u,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt w)
  have v := c.armed a q
  rw [e,OutPort.binary] at v
  have g := (Routing.Op.readied (OutPort.safe (OutPort.bit a)) v.base).1
  have p : Packet.Has (c.packet a q) (-22) 22 (OutPort.word (OutPort.bit a)) := g
  have b (d : OutPort.Digit) : (OutPort.word d).testBit 21=false := by decide +revert +kernel
  exact (p 21 (by decide)).symm.trans (b _)

private theorem direct {x : Row} (l : x (-1)=true) (r : x 1=true) :
    Ruler.frame (toggle x 0) 1=toggle (Ruler.frame x 1) 0 := by
  funext j
  change localRule (toggle x 0 (j+1-1)) (toggle x 0 (j+1)) (toggle x 0 (j+1+1))=_
  unfold toggle
  rw [Int.add_sub_cancel]
  by_cases e : j=0
  · subst j
    change localRule (!x 0) (x 1) (x 2)=(!localRule (x 0) (x 1) (x 2))
    rw [r];cases x 0 <;> rfl
  rw [if_neg e,if_neg e]
  change localRule _ _ _=localRule (x (j+1-1)) (x (j+1)) (x (j+1+1))
  rw [Int.add_sub_cancel]
  by_cases b : j+1=0
  · rw [if_pos b,if_neg (by omega),show j+1+1=1 by omega,r]
    simp [localRule]
  rw [if_neg b]
  by_cases p : j+1+1=0
  · rw [if_pos p,show j+1= -1 by omega,l]
    simp [localRule]
  rw [if_neg p]

variable (speed : c.beat=1)
include speed

theorem location : c.head 1=c.station-1 := by rw [head,one,speed];rfl

theorem pre (w : 0<c.width) : c.raw a q 1 (-1)=true := by
  have e := congrFun (c.restore a q 1) (-1)
  rw [one,speed,lastBit _ _ w] at e
  change localRule (c.raw a q 1 (-1)) (c.raw a q 1 0) (c.raw a q 1 1)=false at e
  have b : c.raw a q 1 1=true := (c.upper a q 1 1 (by decide)).trans rfl
  rw [b] at e
  simpa [localRule] using e

private theorem rawSwitch (w : 0<c.width) : toggle (c.raw a q 1) 0=c.raw a (!q) 1 := by
  have p : Balance.Blank (toggle (c.raw a q 1) 0) := by
    intro j hj
    rw [toggle,if_neg (by omega),blankRaw _ _ _ _ _ (by omega)]
  have r : c.raw a q 1 1=true := (c.upper a q 1 1 (by decide)).trans rfl
  have h : Ruler.frame (toggle (c.raw a q 1) 0) (c.ticks 1)=c.packet a (!q) := by
    have g := c.restore a q 1
    rw [one,speed] at g
    rw [one,speed,direct (pre a q speed w) r,g]
    funext j
    by_cases e : j=0
    · rw [toggle,if_pos e,e,gate,gate]
    rw [toggle,if_neg e,packet,packet,if_neg e,if_neg e]
  funext j
  apply Balance.reflect (c:=j) (t:=c.ticks 1) p ((c.blank a (!q)).back _) _ _ (Int.le_refl _)
  intro i _
  rw [h]
  exact (congrFun (c.restore a (!q) 1) i).symm

theorem switch (w : 0<c.width) :
    toggle (c.board a q 1) (c.station-1)=c.board a (!q) 1 := by
  funext j
  unfold board
  rw [← rawSwitch a q speed w,location speed,toggle,toggle]
  simp [show j-(c.station-1)=0 ↔ j=c.station-1 by omega]

theorem flag (n : Nat) :
    let x := c.board a q n
    let s := active a q n
    (s.pc=.first → ((x c.station && !x (c.station-1))=true ↔ s.y=0)) ∧
    (s.pc=.second → (x (c.station+1)=true ↔ s.y=0)) := by
  cases n with
  | zero =>
    have p : c.board a q 0 (c.station+1)=true := by
      simpa [head,zero] using c.top a q 0
    cases q <;> simp [active,p]
  | succ n =>
    have z : c.board a q (n+1) (c.station+1)=false := by
      apply far;rw [head,mul,speed];omega
    cases n with
    | zero =>
      have l := c.bit a q 1
      have r := c.top a q 1
      rw [location speed,one,speed] at l
      rw [location speed,Int.sub_add_cancel] at r
      cases q <;> simp [active,l,r,flip]
    | succ n =>
      have w : c.board a q (n+1+1) c.station=false := by
        apply far;rw [head,mul,speed];omega
      simp [active,w,z,show n+1+(!q).toNat≠0 by omega]

theorem redirect (w : 0<c.width) (fit : a<2^c.width) (ok : 1≤c.capacity) :
    let edited := toggle (c.board a q 1) (c.station-1)
    c.read edited 0=first a q.toNat ∧
    run edited 1=c.board a (!q) 0 ∧
    ∀ u, detector.fires (run edited u) ↔ u=c.date 1 ∧ q=false ∧ a=0 := by
  simp only [switch a q speed w,readHere fit ok]
  refine ⟨by cases q <;> rfl,by simpa only [speed,Nat.zero_add] using c.next a (!q) 0,?_⟩
  intro u
  simp [c.pulse _ fit 1 ok]

end Rule30.Two.Feedback.Five.Watch.Layout
