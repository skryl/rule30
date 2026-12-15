import Rule30.CompassBellApertureSevenReviseTable

namespace Rule30.Watched.Control.Seven.Edge.Duet.Revise
open FeedRail

variable {N : Nat} {a b : Bool}

theorem quiet (h : 0<N) (a b : Bool) :
    ∀ i<777, ¬alarm.fires (run (flight N a b) i) := by
  intro i u
  exact (information N a b).1 i (by unfold time;omega)

theorem ordinaryLeft (h : 0<N) (a b : Bool) :
    ∀ i : Int,i≤0 → run (flight N a b) 774 i=wall 774 i :=
  Loop.naturalLeft (standard N a b) (fun j l => quiet h a b j (by omega))

theorem away (h : 0<N) (a b : Bool) (i : Int) (u : i≤↑(3:Nat)) :
    intervene N (flight N a b) i=run (flight N a b) 774 i := by
  rw [intervene,flip,if_neg (by unfold site;omega)]

theorem unchanged (h : 0<N) (a b : Bool) :
    ∀ i : Int,i≤0 → intervene N (flight N a b) i=wall 774 i :=
  fun i u => (away h a b i (by omega)).trans (ordinaryLeft h a b i u)

theorem further (h : 0<N) (a b : Bool) :
    ∀ i<3, ¬alarm.fires (run (intervene N (flight N a b)) i) := by
  intro i u
  have l := quiet h a b (774+i) (by omega)
  rw [run_add,Watched.alarm_iff] at l
  rw [Watched.alarm_iff,cone (away h a b) _ 0 (by omega),cone (away h a b) _ 1 (by omega)]
  exact l

theorem stable (h : 0<N) (a b : Bool) : Stable (reset N a b) := by
  have v := Loop.naturalLeft (standard N a b) (quiet h a b)
  intro i u
  rw [reset,cone (away h a b) _ i (by omega),←run_add,v i u]
  rfl

theorem trace (h : 0<N) (a b : Bool) (m : Nat) :
    Prefix (reset N a b) m (filtered N a b m) := by
  have u : Prefix (flight N a b) (m+3+774) (capture (flight N a b) (m+3+774)) :=
    fun i l => (captured _ _ i l).symm
  have v : Prefix (run (flight N a b) 774) (m+3) (before N a b m) :=
    u.part (standard N a b) (fun i l => quiet h a b i (by omega))
  have b0 : Prefix (intervene N (flight N a b)) (m+3) (before N a b m ^^^ 2^(15*N+1)) := by
    intro i l
    rw [intervene,flip,Nat.testBit_xor,Nat.testBit_two_pow,v _ l]
    by_cases e : i=15*N+1
    · subst i;rw [if_pos (by unfold site;omega)];simp
    rw [if_neg (by unfold site;omega)]
    simp [e,Ne.symm e]
  exact b0.part (unchanged h a b) (further h a b)

theorem transmitPrefix {s : Row} {k y : Nat} (h : Stable s)
    (p : Prefix s (38+7*k) y) (e : journey k y=true) (n : Nat) :
    First (shift (15*n) s) (7*k+70*n) := by
  let m := 38+7*k+70*n
  have a : Match (capture s m) y (38+7*k) := by
    intro i l;rw [captured _ _ i (by unfold m;omega),p i l]
  obtain ⟨z,u,g⟩ := journey_ok a e
  have b := (transport n g).completes (u.delayed n)
  rw [shiftTrain] at b
  apply localFirst (m:=m) _ (by unfold m;omega) b
  intro i l
  rw [shift,shift,row]
  by_cases t : i-↑(15*n:Nat)≤0
  · rw [left _ _ t,h _ t]
  obtain ⟨j,v⟩ : ∃ j : Nat,i-↑(15*n:Nat)=1+↑j := ⟨(i-↑(15*n:Nat)-1).toNat,by omega⟩
  rw [v,right,captured _ _ _ (by omega)]

theorem push (N n : Nat) (a b : Bool) :
    reset (N+n) a b=shift (15*n) (reset N a b) := by
  have q : flight (N+n) a b=shift (15*n) (flight N a b) := by
    rw [flight,flight,←shifts,←Nat.left_distrib,show N+n+7=N+7+n by omega]
  have e (s : Row) : flip (shift (15*n) s) (site (N+n))=shift (15*n) (flip s (site N)) := by
    funext i
    simp only [shift,flip]
    simp only [show i-↑(15*n:Nat)=site N ↔ i=site (N+n) by unfold site;omega]
  rw [reset,reset,intervene,intervene,q,moved,e,moved]

theorem postponed (h : base a b≤N) :
    First (reset N a b) (due N a b-777) := by
  obtain ⟨l,_,v,_⟩ := bounds a b
  have z := transmitPrefix (stable l a b) (trace l a b (38+7*count a b)) (valid a b)
    (N-base a b)
  rw [←push,Nat.add_sub_of_le h,
    show 7*count a b+70*(N-base a b)=due N a b-777 by unfold count due;omega] at z
  exact z

theorem edited (h : base a b≤N) :
    First (intervene N (flight N a b)) (due N a b-774) := by
  obtain ⟨l,_,v,_⟩ := bounds a b
  have g : Gap (intervene N (flight N a b)) 3 (reset N a b) :=
    ⟨rfl,further (by omega) a b⟩
  rw [show due N a b-774=3+(due N a b-777) by unfold due;omega]
  exact g.completes (postponed h)

end Rule30.Watched.Control.Seven.Edge.Duet.Revise
