import Rule30.CompassBellApertureSevenQuintRead
import Rule30.CompassBellApertureSevenQuintEditTable

namespace Rule30.Watched.Control.Seven.Edge.Quint
open FeedRail

variable {N : Nat}

theorem capturedControl (u : pad z≤N) (v : 443<time N) (a b : Bool) (m : Nat) :
    Prefix (run (flight N a b z) 443) m (current N a b z m) := by
  have h : Prefix (flight N a b z) (m+443) (capture (flight N a b z) (m+443)) :=
    fun i l => (captured _ _ i l).symm
  have l := (times a b z).2.1
  exact h.part (ready u) (fun i g => (natural a b z u).2 i
    (by unfold time at v;unfold arrival;omega))

theorem generated (u : 22≤N) (a b z : Bool) :
    run (flight N a b z) 443 (site N)=signal a b z := by
  have h := capturedControl (times a b z).1 (by decide) a b 330 248 (by decide)
  have e : flight N a b z=shift (15*(N-22)) (flight 22 a b z) := by
    rw [←shiftFlight,Nat.add_sub_of_le u]
  rw [e,moved,shift,show site N-↑(15*(N-22):Nat)=1+↑(248:Nat) by unfold site;omega,h,measured]

theorem before (u : 14≤N) (a b : Bool) :
    ∀ i<448, ¬alarm.fires (run (flight N a b false) i) :=
  fun i l => (natural a b false (N:=N) (by change 6≤_;omega)).2 i
    (by unfold arrival;omega)

theorem away (u : 14≤N) (a b : Bool) (i : Int) (l : i≤↑(5:Nat)) :
    intervene N (flight N a b false) i=run (flight N a b false) 443 i := by
  rw [intervene,flip,if_neg (by unfold site;omega)]

theorem unchanged (u : 14≤N) (a b : Bool) :
    ∀ i : Int,i≤0 → intervene N (flight N a b false) i=wall 443 i := by
  have h : Stable (flight N a b false) := ready (by change 6≤_;omega)
  intro i l
  rw [away u _ _ _ (by omega)]
  exact Duet.Loop.naturalLeft h (fun j v => before u a b j (by omega)) i l

theorem further (u : 14≤N) (a b : Bool) :
    ∀ i<5, ¬alarm.fires (run (intervene N (flight N a b false)) i) := by
  intro i l
  have h := before u a b (443+i) (by omega)
  rw [run_add,Watched.alarm_iff] at h
  rw [Watched.alarm_iff,cone (away u a b) _ 0 (by omega),cone (away u a b) _ 1 (by omega)]
  exact h

theorem stable (u : 14≤N) (a b : Bool) : Stable (reset N a b) := by
  have h : Stable (flight N a b false) := ready (by change 6≤_;omega)
  have v := Duet.Loop.naturalLeft h (before u a b)
  intro i l
  rw [reset,cone (away u a b) _ i (by omega),←run_add,v i l]
  rfl

theorem trace (u : 14≤N) (a b : Bool) (m : Nat) :
    Prefix (reset N a b) m (filtered N a b m) := by
  have h := capturedControl (N:=N) (z:=false) (by change 6≤_;omega)
    (by unfold time;omega) a b (m+5)
  have q : Prefix (intervene N (flight N a b false)) (m+5)
      (current N a b false (m+5) ^^^ 2^(15*N-82)) := by
    intro i l
    rw [intervene,flip,Nat.testBit_xor,Nat.testBit_two_pow,h _ l]
    by_cases e : i=15*N-82
    · subst i;rw [if_pos (by unfold site;omega)];simp
    rw [if_neg (by unfold site;omega)]
    simp [e,Ne.symm e]
  exact q.part (unchanged u a b) (further u a b)

theorem push (N n : Nat) (a b : Bool) :
    reset (N+n) a b=shift (15*n) (reset N a b) := by
  have e (s : Row) : flip (shift (15*n) s) (site (N+n))=shift (15*n) (flip s (site N)) := by
    funext i
    simp only [shift,flip,show i-↑(15*n:Nat)=site N ↔ i=site (N+n) by unfold site;omega]
  rw [reset,reset,intervene,intervene,shiftFlight,moved,e,moved]

theorem postponed (u : 14≤N) (a b : Bool) :
    First (reset N a b) (due N a b-448) := by
  have l := Nat.le_refl 14
  have z := Duet.Revise.transmitPrefix (stable l a b) (trace l a b (38+7*count a b))
    (validCourse a b) (N-14)
  rw [←push,Nat.add_sub_of_le u,
    show 7*count a b+70*(N-14)=due N a b-448 by
      cases a <;> cases b <;> simp [count,due] <;> omega] at z
  exact z

theorem edited (u : 14≤N) (a b : Bool) :
    First (intervene N (flight N a b false)) (due N a b-443) := by
  have g : Gap (intervene N (flight N a b false)) 5 (reset N a b) :=
    ⟨rfl,further u a b⟩
  rw [show due N a b-443=5+(due N a b-448) by unfold due;omega]
  exact g.completes (postponed u a b)

theorem early (u : 16≤N) (a b : Bool) :
    Prefix (run (intervene N (flight N a b false)) (time N-443)) (span 4) (word 4) := by
  have q (i : Nat) (l : i<time N-448) : ¬alarm.fires (run (reset (N-2) a b) i) :=
    (postponed (N:=N-2) (by omega) a b).2 i
      (by unfold time at l;cases a <;> cases b <;> simp [due] <;> omega)
  have v := untouched (stable (N:=N-2) (by omega) a b) (by unfold time;omega) q
  rw [←push,Nat.sub_add_cancel (by omega)] at v
  rw [show time N-443=5+(time N-448) by unfold time;omega,run_add]
  exact v

end Rule30.Watched.Control.Seven.Edge.Quint
