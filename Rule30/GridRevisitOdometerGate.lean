import Rule30.GridRevisitOdometerLow

/-!
When the front reaches the low three digits the controlling pair
changes. This changes which lower-digit conjunction toggles the
returned high bit. There is a one-cell causal check at phase nine.
-/
namespace Rule30.Grid.Revisit.Meter
open HiddenTile
open Ruler (frame)
open Buffer (idlePair)
open Threshold (Delay)

def gate (v : Low) (arrived : Bool) :=
  !(high v ^^ (if arrived then last v && !middle v else middle v && !last v))

def set (x : Row) : Row := fun i => if i=0 then true else x i

structure Opening (x : Row) (arrived : Bool) : Prop where
  common : ∀t,t<9 → Strip (frame x t) 0 2 (idlePair t)
  select : Strip (frame x 9) 0 2 (if arrived then 0 else 3)

variable {x : Row} {a d n : Nat} {v : Low} {b : Bool}

set_option maxHeartbeats 6000000 in
private theorem pairAt : ∀i : Fin Pace.seam.count,
    let p := Turn.path (Pace.seam.width i,Pace.seam.value i) 9
    2≤p.1 ∧ p.2%4=0 := by decide +kernel

theorem opens (h : Pace.seam.On x 0) : Opening x true := by
  have g : Buffer.Signal x 0 false := ⟨fun _ l => False.elim (Nat.not_lt_zero _ l),h⟩
  refine ⟨(Turn.contact g).1,?_⟩
  obtain ⟨i,l,q⟩ := h
  have u := pairAt ⟨i,l⟩
  have e := Turn.pathStep (show Turn.Present x 0 0
    (Pace.seam.width i,Pace.seam.value i) from q) 9
  exact Strip.trim e u.1 u.2

theorem opening (h : Delay x 0 d) {n : Nat} (l : n≤d) :
    Opening (frame x (17*n)) (decide (n=d)) := by
  by_cases k : n=d
  · subst n
    rw [decide_eq_true (by rfl : d=d)]
    exact opens h.2
  rw [decide_eq_false k]
  have u (t : Nat) (ht : t≤9) : Strip (frame (frame x (17*n)) t) 0 2 (idlePair t) := by
    rw [←Ruler.add]
    have e := h.1 (17*n+t) (by omega)
    unfold idlePair clock at e ⊢
    rwa [show (17*n+t)%17=t%17 by omega] at e
  exact ⟨fun t ht => u t (by omega),u 9 (by decide)⟩

theorem window (h : Strip x (-5) 5 (code v)) (p : Opening x b) :
    let y := frame x 7
    y (-5)=high v ∧ y (-4)=middle v ∧ y (-3)=(!last v) ∧
    y (-2)=true ∧ y (-1)=true :=
  physical (advance h (fun _ l => p.common _ (by omega)))

private theorem compute (a : Strip x (-5) 5 (layer v 9)) (q : Fin 4)
    (p : Strip x 0 2 q.val) : frame x 3 (-5)=gate v (decide (q.val=0)) := by
  have h : Strip (frame x 0) (-5) 7 (2^5*q.val+layer v 9) := by
    rw [Ruler.origin]
    exact Pace.join a p (width v 9)
  have u := h.next.next.next 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at u
  rw [u]
  exact (by decide +kernel : ∀v : Low, ∀q : Fin 4,
    (tick (tick (tick (2^5*q.val+layer v 9)))).testBit 0=
      gate v (decide (q.val=0))) v q

theorem output (h : Strip x (-5) 5 (code v)) (p : Opening x b) :
    frame x 12 (-5)=gate v b := by
  have g := advance h p.common
  rw [show 12=9+3 by rfl,Ruler.add]
  cases b
  · exact compute g 3 p.select
  exact compute g 0 p.select

theorem override (h : Strip x (-5) 5 (code v)) (p : Opening x true) :
    frame (set (frame x 9)) 3 (-5)=gate v false := by
  have g := advance h p.common
  have u : Strip (set (frame x 9)) (-5) 5 (layer v 9) := by
    intro i hi
    rw [set,if_neg (by omega)]
    exact g _ hi
  have e : Strip (set (frame x 9)) 0 2 1 := by
    intro i hi
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rfl
    rw [set,if_neg (by decide)]
    exact p.select 1 (by decide)
  exact compute u 1 e

theorem Ready.direct (h : Ready x a d) (l : n≤d) :
    let y := frame x (17*n+7)
    let v := low (a+n)
    y (-5)=high v ∧ y (-4)=middle v ∧ y (-3)=(!last v) ∧
      frame x (17*n+12) (-5)=gate v (decide (n=d)) := by
  have c := opening h.pulse l
  have u := h.lowBits l
  have p := window u c
  rw [Ruler.add,Ruler.add x (17*n) 12]
  exact ⟨p.1,p.2.1,p.2.2.1,output u c⟩

theorem Ready.sensitive (h : Ready x a d) :
    let v := low (a+d)
    let y := frame x (17*d+9)
    y 0=false ∧
      (frame (set y) 3 (-5)≠frame y 3 (-5) ↔ middle v≠last v) := by
  have p := opens h.pulse.2
  have u := h.lowBits (Nat.le_refl _)
  have g := p.select 0 (by decide)
  have e := output u p
  rw [show 12=9+3 by rfl,Ruler.add] at e
  dsimp only
  rw [Ruler.add x (17*d) 9,override u p,e]
  exact ⟨g,(by decide : ∀v : Low,gate v false≠gate v true ↔ middle v≠last v) _⟩

end Rule30.Grid.Revisit.Meter
