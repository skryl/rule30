import Rule30.CompassBellApertureSevenMirrorPacket

/-!
A single data-cell flip at any eligible physical tick is equivalent,
for the stationary alarm, to a one-time substitution of the appendant
at an active generated instruction of the source.
-/
namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Scan ScanHead FeedRail

variable {L R d i : Nat} {x : Line} {s : Row}

def alter (x : Line) (k : Nat) (v : Bool) : Line :=
  fun j => if j=k then binary v false else x j

theorem Mirror.value (g : Mirror s L R d x) (l : 1<i) :
    x (d+L+i)=binary (s i) false := by
  have p : ∀ z : Digit,z=binary (bit z) (tag z) := by decide
  rw [p (x (d+L+i)),g.marks,label,decide_eq_false (by omega),
    show d+L+i=d+(L+i) by omega,g.data,show (↑(L+i:Nat)-↑L:Int)=↑i by omega]

theorem Mirror.alter (g : Mirror s L R d x) (l : 1<i) (u : i≤15*R+d) :
    Mirror (flip s i) L R d (alter x (d+L+i) (!s i)) := by
  refine ⟨g.apart,?_,?_,?_,?_⟩
  · intro j
    rw [shift,flip,if_neg (by omega)]
    exact g.left j
  · intro j h
    rw [flip,if_neg (by omega),g.right _ h]
  · intro j
    rw [Anchor.alter,flip]
    by_cases h : d+j=d+L+i
    · rw [if_pos h,(Scan.read _ _).1,if_pos (by omega),show (↑j-↑L:Int)=i by omega]
    rw [if_neg h,if_neg (by omega),g.data]
  intro j
  rw [Anchor.alter]
  split
  · rename_i h
    rw [(Scan.read _ _).2,label,decide_eq_false (by omega)]
  exact g.marks _

def alive (c : Configuration) := ∀ j,¬CTS.halted (iterateSource CTS.next c j)

theorem Matches.alive {a b : Configuration} (h : Matches a b) (p : alive b) : alive a := by
  obtain ⟨i,j,z,f,g⟩ := h
  intro k empty
  have after (n : Nat) : CTS.halted (iterateSource CTS.next a (k+n)) := by
    induction n with
    | zero => exact empty
    | succ n ih =>
      have e (u : Nat) (c : Configuration) :
          iterateSource CTS.next c (u+1)=CTS.next (iterateSource CTS.next c u) := by
        induction u generalizing c with
        | zero => rfl
        | succ u ht => exact ht (CTS.next c)
      rw [←Nat.add_assoc,e]
      unfold CTS.halted at ih ⊢
      rw [CTS.next,ih]
      exact ih
  have r := after i
  rw [Nat.add_comm,f.arrive,←g.arrive] at r
  exact p _ r

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem atFrame (h : Support s L R) (g : Link s L d x) (l : 1<i) (r : i≤15*R+d) :
    let v := run s d i
    let j := relative (exponent L R d) d (d+L+i) (binary v false)
    ∃ c, table.Clear (table.state 0 (frame L R d x)) j c ∧ Fires d (binary v false) c ∧
      (reports (redirect c (address d (binary (!v) false))) ↔ alarm.eventually (flip (run s d) i)) ∧
      (¬alarm.eventually (flip (run s d) i) → alive (redirect c (address d (binary (!v) false)))) := by
  have b := g.current h
  let y := alter x (d+L+i) (!(run s d i))
  have z : Mirror (flip (run s d) i) L R d y := b.alter l r
  obtain ⟨c,a,f,e⟩ := oneDigit (L:=L) (R:=R) (d:=d) (i:=d+L+i) (x:=x) (y:=y)
    (by unfold width;omega) (fun j t => (if_neg t).symm)
  rw [b.value l] at a f
  rw [show y (d+L+i)=binary (!(run s d i)) false from if_pos rfl] at e
  exact ⟨c,a,f,e.iff.trans z.exact.symm,fun h => e.alive (z.forever h)⟩

theorem replace (h : Support s L R) (q : ∀ j<d,¬alarm.fires (run s j))
    (u : 16≤d) (l : 1<i) (r : i≤15*R+d) :
    let v := run s d i
    ∃ j c, (input s L R).length≤j ∧ table.Clear (begin s L R) j c ∧
      Fires d (binary v false) c ∧
      (reports (redirect c (address d (binary (!v) false))) ↔ alarm.eventually (flip (run s d) i)) ∧
      (¬alarm.eventually (flip (run s d) i) → alive (redirect c (address d (binary (!v) false)))) := by
  obtain ⟨m,x,_,p,g⟩ := track h d q
  obtain ⟨c,a,f,e⟩ := atFrame h g l r
  refine ⟨_,c,?_,p.add a,f,e⟩
  have v := (large s L R d u).2
  unfold relative Scan.period at *
  omega

end Rule30.Watched.Control.Seven.Edge.Anchor
