import Rule30.BobbinLogicReturnCallsAgesEdge

/-! The guard sees a Tail.fixed suffix 2. The next write would multiply
its length by 5 for each emitted digit. A suffix 4, in contrast,
survives a pair of shifts as a 4 and conflicts with the payload. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Edge
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
open Tail
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem lastFour : Propagates [1] [4] [4] := by
  have g : Sends [1] [4] [1] [3,4] := ⟨rfl,rfl⟩
  intro i u v t h
  exact (edge g t h).trans ⟨[3],rfl⟩

theorem idleFour (n : Nat) : Propagates (idle n) [4] [4] := by
  induction n with
  | zero =>
    intro i u v g e
    have m : i=[] := List.eq_nil_of_length_eq_zero
      (by rw [← Action.length u i,g.1];rfl)
    subst i
    rw [←g.2]
    exact e
  | succ n ih => exact lastFour.thenRun ih

theorem firstJump : Propagates jump [4] [4,0] := by
  have g : Sends
      [3,3,3,4,4,4,4,4,4,3,4,3,4,4,4,2,3,0,3,1,4,3,2,0,3,1,2,4,2,3,3,2,0,1,0,2,3] [4] jump
      [0,1,3,0,0,4,0,4,1,2,3,2,3,4,3,3,4,1,3,4,4,3,4,0,4,0,1,1,2,4,4,0] := by
    apply Reel.sound
    decide +kernel
  intro i u v t h
  exact (edge g t h).trans ⟨[0,1,3,0,0,4,0,4,1,2,3,2,3,4,3,3,4,1,3,4,4,3,4,0,4,0,1,1,2,4],rfl⟩

theorem secondJump : Propagates jump [4,0] [4] := by
  have g : Sends
      [3,2,4,4,4,4,4,4,4,3,3,1,4,4,4,2,3,4,2,3,1,2,0,0,4,0,0,3,2,2,1,2,4,3,1,3,2] [4,0] jump
      [2,4,3,4,3,3,4,4,0,3,4,3,4,0,0,1,1,3,4,3,3,0,2,4,0,2,2,0,1,2,3,4,0,0,4,1,3,0,3,4,1,2,3,4,0,1,2,4,1,4,3,1,1,2,4,1,1,2,0,1,4] := by
    apply Reel.sound
    decide +kernel
  intro i u v t h
  exact (edge g t h).trans ⟨[2,4,3,4,3,3,4,4,0,3,4,3,4,0,0,1,1,3,4,3,3,0,2,4,0,2,2,0,1,2,3,4,0,0,4,1,3,0,3,4,1,2,3,4,0,1,2,4,1,4,3,1,1,2,4,1,1,2,0,1],rfl⟩

theorem twiceFour (n : Nat) (a : n%2=0) : Propagates (shifts n) [4] [4] := by
  match n with
  | 0 => exact idleFour 0
  | 1 => contradiction
  | n+2 => exact ((twiceFour n (by omega)).thenRun firstJump).thenRun secondJump

theorem pathFour (q n : Nat) (a : n%2=0) :
    Propagates (Tail.path true q n) [4] [4] := by
  exact (idleFour 6).thenRun ((twiceFour n a).thenRun (idleFour _))

def carry (w : Bool → Word) (b : Bool) := (pushed w b).reverse

theorem size (w : Bool → Word) (b : Bool) : (carry w b).length=(w b).length*2 := by
  have h (s : Word) : (mark s).length=s.length*2 := by
    induction s with
    | nil => rfl
    | cons b s ih => simp [mark] at *; omega
  simp only [carry,pushed,List.reverse_reverse,h,List.length_reverse]

theorem nonempty {w : Bool → Word} {b : Bool} :
    carry w b≠[] ↔ w b≠[] := by
  simp only [Ne,← List.length_eq_zero_iff,size]
  omega

variable {e : Bool} {w : Bool → Word} {c : Block} {f : Bool → Program} {u : Program}

theorem guardFour (g : Valid e w c f u) (h : Ends c.test.middle [4]) :
    Ends c.data.middle [4] :=
  idleFour 81 (g.1 true).1 h

theorem dataFour (g : Valid e w c f u) (h : Ends c.data.middle [4]) :
    w true=[] ∧ Ends (f true).middle [4] := by
  have a : Tail.count (pushed w) true%2=0 := by
    have b := size w true
    rw [carry,List.length_reverse] at b
    rw [Tail.count,b];omega
  have r := pathFour (Tail.cost (pushed w)) _ a (g.2 true).1 h
  change Ends ((f true).middle ++ Reel.ticks 2 (value (carry w true))) [4] at r
  cases d : carry w true with
  | nil =>
    have m : w true=[] := by
      apply Classical.byContradiction; intro y
      exact (nonempty.mpr y) d
    rw [d,value,show Reel.ticks 2 0=[] from rfl,List.append_nil] at r
    exact ⟨m,r⟩
  | cons b s =>
    have p : value (carry w true)≠0 := by
      rw [d,value];cases b <;> simp [digit] <;> omega
    obtain ⟨k,y⟩ := Nat.exists_eq_succ_of_ne_zero p
    rw [y,Reel.ticks,Action.rep.back,←List.append_assoc] at r
    obtain ⟨v,x⟩ := r
    have z := congrArg List.getLast? x
    simp at z

theorem guardTwo (g : Valid e w c f u) {n : Nat} (h : Ends c.test.middle (Reel.ticks 2 n)) :
    Ends c.data.middle (Reel.ticks 2 n) :=
  edge (Reel.copies (Tail.fixed 81) n) (g.1 true).1 h

theorem dataTwo (g : Valid e w c f u) (b : Bool) {n : Nat} (l : 0<n)
    (h : Ends c.data.middle (Reel.ticks 2 n)) :
    ∃m,n≤m ∧ (w b≠[] → n<m) ∧ Ends (f b).middle (Reel.ticks 2 m) := by
  obtain ⟨m,ge,gt,y⟩ := after n l (carry w b)
  have a := edge (pushes b (Tail.cost (pushed w)) (Tail.count (pushed w) b) n) (g.2 b).1 h
  rw [carry,List.length_reverse] at y
  change 5^(Tail.count (pushed w) b)*n=m+payload (pushed w) b at y
  rw [y,Reel.ticks_add] at a
  exact ⟨m,ge,fun t => gt (nonempty.mpr t),a.cancel⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Edge
