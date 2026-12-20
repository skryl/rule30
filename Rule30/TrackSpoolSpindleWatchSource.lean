import Rule30.TrackSpoolSpindleWatchBank

/-!
The live Z marker in one lane controls its generated contribution
to the full eight-rule decoder. None of the other lane inputs or
programs change, including those used for padding and phase.
-/
namespace Rule30.TrackSpool.Spindle.Watch
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)
open Reel (Plan atLane)
set_option maxHeartbeats 6500000
set_option maxRecDepth 5500

variable {P : Word} {n k i r : Nat} {D : Plan} {s : Control} {u : List Control}

def marker (P : Word) (n k : Nat) (D : Plan) (i : Nat) := initial P n k D i-60
def trial (P : Word) (n k : Nat) (D : Plan) (i : Nat) (u : List Control) (d : Bool) :=
  changed (bank P n k D u) (initial P n k D i) d

theorem lane (P : Word) (D : Plan) (h : (padded n k u)[i]?=some s) :
    let x := bank P n k D u
    let j := initial P n k D i
    Mounted x j s.drive (part k s) ∧ Reel.Lane (frame x (elapsed k))
      (atLane P n (scale D k) i) P i 0 n (value k s) (D.ops i) := by
  obtain ⟨a,g⟩ := ready P D h
  have v := deliver a g
  rw [show initial P n k D i-↑(part k s).width=atLane P n (scale D k) i by
    change initial P n k D i-↑(offset k)=_
    rw [initial,Int.add_sub_cancel]] at v
  dsimp only
  rw [Reel.Lane,Pass.initial]
  exact ⟨(mount a g).1,v⟩

theorem fired (P : Word) (n k : Nat) (D : Plan) (u : List Control) :
    Reel.Bank (frame (bank P n k D u) (elapsed k)) P n D (inputWord k u) (scale D k) := by
  intro i b h
  rw [←mapped,List.getElem?_map] at h
  cases e : (padded n k u)[i]? with
  | none => simp [e] at h
  | some s =>
    rw [e] at h
    have m := Option.some.inj (show some (value k s)=some b from h)
    rw [←m]
    exact (lane P D e).2

theorem targeted (P : Word) (D : Plan) (h : (padded n k u)[i]?=some s) (d : Bool) :
    let x := frame (bank P n k D u) 41
    let y := trial P n k D i u d
    let j := marker P n k D i
    x j=s.drive ∧ y j=d ∧ (∀l,l≠j → y l=x l) ∧
    Reel.Lane (frame y (elapsed k-41)) (atLane P n (scale D k) i)
      P i 0 n ((part k s).eval d) (D.ops i) := by
  obtain ⟨m,_,z⟩ := lane P D h
  obtain ⟨f,g,t,_,a,e⟩ := m.switched d
  have r : initial P n k D i-↑(part k s).width=atLane P n (scale D k) i := by
    change initial P n k D i-↑(offset k)=_
    rw [initial,Int.add_sub_cancel]
  rw [r] at a e
  dsimp only
  rw [Reel.Lane,Pass.initial]
  refine ⟨f,g,t,a,?_⟩
  intro l v
  exact (e _ (by omega)).trans (z _ v)

theorem outside (P : Word) (n k : Nat) (D : Plan) (e : i≠r) {q : Int}
    (l : atLane P n (scale D k) r-↑(Reel.span P n D.width)≤q)
    (z : q<atLane P n (scale D k) r+8) :
    q+2*↑(elapsed k-41:Nat)<marker P n k D i ∨ marker P n k D i<q := by
  unfold marker initial atLane at *
  have a : Reel.span P n D.width+2*elapsed k+8≤Reel.pitch P n (scale D k) := by
    unfold Reel.pitch Reel.span scale
    omega
  have w : 60≤offset k ∧ offset k≤2*elapsed k := by
    unfold offset elapsed time turns
    omega
  have b (u v : Nat) (c : u<v) :
      (Reel.pitch P n (scale D k):Int)*(↑u+1)≤(Reel.pitch P n (scale D k):Int)*↑v :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  by_cases g : i<r
  · have f := b i r g
    rw [Int.mul_add,Int.mul_one] at f
    right;omega
  have f := b r i (by omega)
  rw [Int.mul_add,Int.mul_one] at f
  left;omega

theorem stable (P : Word) (n k : Nat) (D : Plan) (u : List Control) (d : Bool)
    (e : i≠r) {q : Int}
    (l : atLane P n (scale D k) r-↑(Reel.span P n D.width)≤q)
    (z : q<atLane P n (scale D k) r+8) :
    frame (trial P n k D i u d) (elapsed k-41) q=frame (bank P n k D u) (elapsed k) q := by
  have p : 41+(elapsed k-41)=elapsed k := by unfold elapsed time turns;omega
  have a := outside P n k D e l z
  have m : frame (bank P n k D u) (elapsed k)=frame (frame (bank P n k D u) 41)
      (elapsed k-41) := by rw [←Ruler.add,p]
  rw [m]
  apply light_cone
  intro j w t
  unfold marker at a
  rw [trial,changed,Thread.edit,Forward.put,if_neg (by omega)]

theorem rest (P : Word) (D : Plan) (d : Bool) (e : i≠r)
    {b : Bool} (h : (Reel.padded (inputWord k u) n)[r]?=some b) :
    Reel.Lane (frame (trial P n k D i u d) (elapsed k-41)) (atLane P n (scale D k) r)
      P r 0 n b (D.ops r) := by
  obtain ⟨a,z⟩ := fired P n k D u r b h
  constructor
  · intro m l
    rw [stable P n k D u d e (by omega) (by omega)]
    exact a m l
  intro m l
  have c := l
  rw [Reel.size,D.size] at c
  have t : m<Reel.span P n D.width := c
  rw [stable P n k D u d e (by omega) (by omega)]
  exact z m l

/-- Editing the generated Z of a single stage at a generated tick
updates exactly one decoded X input. Every subsequent program is fixed. -/
theorem cause (P : Word) (n k : Nat) (D : Plan) (h : u[i]?=some s) (d : Bool) :
    let x := frame (bank P n k D u) 41
    let y := trial P n k D i u d
    let j := marker P n k D i
    x j=s.drive ∧ y j=d ∧ (∀l,l≠j → y l=x l) ∧
    Reel.Bank (frame y (elapsed k-41)) P n D ((inputWord k u).set i ((part k s).eval d)) (scale D k) := by
  have l : i<u.length := by
    by_cases p : i<u.length
    · exact p
    rw [List.getElem?_eq_none (by omega)] at h
    contradiction
  have m : i<(inputWord k u).length := by rw [inputWord,List.length_map];exact l
  obtain ⟨a,b,z,w⟩ := targeted (i:=i) (n:=n) (k:=k) (u:=u) (s:=s) P D
    (by rw [padded,List.getElem?_append_left l,h]) d
  refine ⟨a,b,z,?_⟩
  intro r g f
  rw [Reel.padded,←List.set_append_left i _ m] at f
  by_cases e : i=r
  · subst r
    rw [List.getElem?_set_self (by rw [List.length_append];omega),Option.some.injEq] at f
    rw [←f];exact w
  rw [List.getElem?_set_ne e] at f
  exact rest P D d e f

end Rule30.TrackSpool.Spindle.Watch
