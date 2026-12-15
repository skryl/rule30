import Rule30.ForwardLoomAlternatingCode

/-! Each joint generation lowers both physical distances by one
period and changes the carried bit in the same uninterrupted orbit. -/
namespace Rule30.ForwardLoom.Alternating
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (Packet mark atSite)
open Trim (exampleCode exampleTable)

def Stage (x : Row) (n m : Nat) (b : Bool) :=
  ∃ y, Packet y (11*n) b ∧ x=Toggle.join y (286*m)

variable {x : Row} {n m : Nat} {b : Bool}

theorem Stage.read (h : Stage x n m b) :
    x (12+143*↑n)=(!b) ∧ x (10+143*↑n)=false := by
  obtain ⟨y,q,rfl⟩ := h
  rw [Toggle.join,if_neg (by dsimp [Toggle.ray];omega),
    Toggle.join,if_neg (by dsimp [Toggle.ray];omega),
    show 12+143*↑n=atSite (11*n)+4 by dsimp [atSite,site];omega,
    show 10+143*↑n=atSite (11*n)+2 by dsimp [atSite,site];omega]
  exact q.tag

theorem Stage.next (h : Stage x (n+1) (m+1) b) :
    Stage (run x 286) n m (!b) ∧ ∀ t<286, ¬lit (run x t) := by
  obtain ⟨y,q,rfl⟩ := h
  have p (s : Nat) (hs : s<286) : Toggle.Clear (run y s) (286*(m+1)-s) := by
    intro i hi
    rw [(q.wave.run s).1 i (by dsimp [site,center];omega),Toggle.plain]
    apply same
    dsimp [phase,center,site]
    omega
  constructor
  · rw [Toggle.countdown (by omega) p,show 286*(m+1)-286=286*m by omega]
    refine ⟨run y 286,?_,rfl⟩
    rw [Nat.mul_succ] at q
    have u := q.travel
    rw [show mark 11=true by decide,Bool.xor_true] at u
    exact u
  intro t ht
  rw [Toggle.countdown (by omega) (fun i hi => p i (by omega))]
  exact (p t ht).dark

theorem ready (n m : Nat) :
    Stage (run (encode.row (tape n m)) 816) n m false ∧
    ∀ t<816, ¬lit (run (encode.row (tape n m)) t) := by
  let y := Toggle.east (Memory.raw 0 true) n
  have p (s : Nat) (hs : s<816) :
      Toggle.Clear (run y s) (Toggle.due (Relay.depth 0) m-s) := by
    intro i hi
    rw [Toggle.track (Toggle.movingArmed (Memory.top 0 true) n) _ _
      (by dsimp [site];omega) (fun j hj => (Toggle.transitTime 0 n).2 j
        (by dsimp [Toggle.due,Relay.depth];omega)),Toggle.plain]
    apply same
    dsimp [Toggle.due,Relay.depth]
    omega
  rw [row,Toggle.line]
  constructor
  · rw [Toggle.countdown (by dsimp [Toggle.due,Relay.depth];omega) p,
      show Toggle.due (Relay.depth 0) m-816=286*m by dsimp [Toggle.due,Relay.depth];omega]
    refine ⟨run y 816,?_,rfl⟩
    have g := Toggle.dispatch 0 n
    rw [Nat.add_comm (8*Relay.depth 0)] at g
    have u := g.travel
    rw [←run_add,show mark (8*Relay.depth 0)=false by decide] at u
    exact u
  intro t ht
  rw [Toggle.countdown (by dsimp [Toggle.due,Relay.depth];omega) (fun i hi => p i (by omega))]
  exact (p t ht).dark

theorem synced (n m k : Nat) (a : k≤n) (c : k≤m) :
    Triad.view exampleTable rfl (iterateSource exampleTable.advance
      (exampleTable.start (tape n m)) k)=state (n-k) (m-k) (mark k) ∧
    Stage (run (encode.row (tape n m)) (816+286*k)) (n-k) (m-k) (mark k) ∧
    ∀ t<816+286*k, ¬lit (run (encode.row (tape n m)) t) := by
  rw [Triad.along,start,show Triad.table exampleTable rfl=exampleCode from rfl]
  induction k with
  | zero => exact ⟨rfl,ready n m⟩
  | succ k ih =>
    obtain ⟨s,p,d⟩ := ih (by omega) (by omega)
    rw [show n-k=n-(k+1)+1 by omega,show m-k=m-(k+1)+1 by omega] at s p
    have f : mark (k+1)=(!mark k) := by unfold mark;apply Bool.eq_iff_iff.mpr;simp;omega
    have z (q : Triad.State) (i : Nat) :
        iterateSource (Triad.step exampleCode) q (i+1)=
          Triad.step exampleCode (iterateSource (Triad.step exampleCode) q i) := by
      induction i generalizing q with
      | zero => rfl
      | succ i h => exact h _
    obtain ⟨l,r⟩ := p.next
    rw [f,show 816+286*(k+1)=816+286*k+286 by omega,z,s,descend,run_add]
    refine ⟨rfl,l,?_⟩
    intro t ht
    by_cases e : t<816+286*k
    · exact d _ e
    rw [show t=816+286*k+(t-(816+286*k)) by omega,run_add]
    exact r _ (by omega)

end Rule30.ForwardLoom.Alternating
