import Rule30.DoubleRelayAltWire

/-!
Every shared DECJZ X is reached with alternating physical X-zero
bits. Its isolated selector chooses the actual amount presented to
the return instruction and the orientation of all later tests.
-/
namespace Rule30.Two.RelayAlt
open Feedback.Wall
open Choice (board center)
open Choice.Index (tag)
open Loop (slots gap base config rate PC)

def order (x y w : Nat) := decide (y<x) ^^ odd (gap x y-(w+1))

theorem oriented (x y w : Nat) (g : Bool) (h : w<gap x y) :
    (result x y g ^^ odd w)=order x y w := by
  have u : x≠y := by unfold gap at h;omega
  have v : (odd (gap x y-1) ^^ odd w)=odd (gap x y-(w+1)) := by
    apply Bool.eq_iff_iff.mpr;simp [odd];omega
  rw [result,Stage.final,Stage.side,if_neg u,Stage.turns,order,← v,Bool.xor_assoc]

theorem alternates (x y w : Nat) (h : w+1<gap x y) :
    order x y w=(!order x y (w+1)) := by
  rw [order,order,show gap x y-(w+1)=gap x y-(w+1+1)+1 by omega,odd_succ]
  cases decide (y<x) <;> cases odd (gap x y-(w+1+1)) <;> rfl

theorem repeated (x y w : Nat) (g : Bool) (h : w<gap x y)
    (b : Nat) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let k := slots x y-base (w+1)
    let t := 1040*k+4
    let c := center (base (w+1)) (padding x y)
    let z := run (install x y g) t
    current z b=some (config .branch (order x y w) (w+1) 0) ∧
    z (c+72)=order x y w ∧ z (c+74)=order x y w := by
  obtain ⟨p,q,e,_,_,_⟩ := start_facts w h
  have u := (enter p q g).branch w h (by omega) hb
  dsimp only at u ⊢
  rw [pass,e,Nat.sub_self,oriented x y w g h] at u
  rw [run_add]
  exact u

def relief (w : Nat) (v : Bool) := config (.relief v) v 0 (rate v (w+1))

theorem totals (w : Nat) :
    relief w false=⟨.relief false,0,w+1⟩ ∧ relief w true=⟨.relief true,2*(w+1),0⟩ := by
  simp [relief,config,rate,Loop.double_eq]

variable {x y b w : Nat} {g u : Bool} {z : Row}

theorem Live.amount (o : Live x y g (.out w 0) u z) (h : w<gap x y)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    current (run z (1040*w+4)) b=some (relief w (u ^^ odd w)) := by
  have p : Stage.Legal (gap x y) (.out 0 w) := by rw [Stage.Legal];omega
  have q : Later (.out 0 w) := by simp [Later]
  have e : (Stage.out w 0).left-(Stage.out 0 w).left=w := by simp [Stage.left];omega
  have v := o.advance p q (by simp [Stage.left])
  rw [e] at v
  rw [run_add,v.read 4 (by decide) (by omega) hb]
  simp only [Stage.checkpoint,Stage.turns,Nat.zero_add]
  rfl

def test (z : Row) (w pad : Nat) (e : Bool) := change z (base (w+1)) pad e

theorem Live.tested (o : Live x y g (start (gap x y) w) u z) (h : w<gap x y)
    (e : Bool) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let p := u ^^ odd w
    let a := test z w (padding x y) e
    let c := center (base (w+1)) (padding x y)
    current a b=some (config .branch p (w+1) 0) ∧
    a (c+72)=(p ^^ e) ∧ a (c+74)=p ∧
    Live x y g (.out w 0) (u ^^ e) (run a 1036) ∧
    current (run a (1040*(w+1))) b=some (relief w (p ^^ e)) ∧
    (∀ t, detector.fires (run a t) ↔ 4+t=Choice.time (base (w+1)) (padding x y) ∧ (u ^^ e)=false) := by
  obtain ⟨_,_,l,k,t,q⟩ := start_facts w h
  have v := o.respond e (by rw [l,Loop.successor];omega) hb
  dsimp only at v ⊢
  rw [t,k,l,(q _).2] at v
  refine ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,?_,v.2.2.2.2⟩
  have a := v.2.2.2.1.amount h hb
  rw [← run_add,show 1036+(1040*w+4)=1040*(w+1) by omega,
    show (u ^^ e ^^ odd w)=(u ^^ odd w ^^ e) by cases u <;> cases e <;> cases odd w <;> rfl] at a
  exact a

def fork (x y w : Nat) (g e : Bool) :=
  test (run (install x y g) (1040*(slots x y-base (w+1)))) w (padding x y) e

theorem decisive (x y w : Nat) (g e : Bool) (h : w<gap x y)
    (b : Nat) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let a := fork x y w g e
    let c := center (base (w+1)) (padding x y)
    current a b=some (config .branch (order x y w) (w+1) 0) ∧
    a (c+72)=(order x y w ^^ e) ∧ a (c+74)=order x y w ∧
    current (run a (1040*(w+1))) b=some (relief w (order x y w ^^ e)) ∧
    (∀ j<w, let t := 1040*(base (w+1)-base (j+1))
            let r := order x y j ^^ e
            let z := run a t
            current z b=some (config .branch r (j+1) 0) ∧
            z (center (base (j+1)) (padding x y)+72)=r) ∧
    (detector.eventually a ↔ (result x y g ^^ e)=false) := by
  obtain ⟨p,q,l,_,_,_⟩ := start_facts w h
  have v := (enter p q g).tested h e hb
  dsimp only at v ⊢
  rw [pass,l,oriented x y w g h] at v
  obtain ⟨a,b0,c,o,k,d⟩ := v
  refine ⟨a,b0,c,k,?_,?_⟩
  · intro j u
    have r := Loop.mono (show j+1≤w by omega)
    have f : (Stage.out w 0).left+1=base (w+1) := by simp [Stage.left,Loop.successor];omega
    have i : (Stage.out w 0).left≥base (j+1) := by rw [Loop.successor] at f;omega
    have s := o.branch j (by omega) i hb
    dsimp only at s
    rw [← run_add,show 1036+(1040*((Stage.out w 0).left-base (j+1))+4)=
        1040*(base (w+1)-base (j+1)) by omega,
      show (result x y g ^^ e ^^ odd j)=(result x y g ^^ odd j ^^ e) by
        cases result x y g <;> cases e <;> cases odd j <;> rfl,
      oriented x y j g (by omega)] at s
    exact ⟨s.1,s.2.1⟩
  constructor
  · rintro ⟨t,a0⟩;exact ((d t).mp a0).2
  intro u
  exact ⟨_,(d (Choice.time (base (w+1)) (padding x y)-4)).mpr
    ⟨by unfold Choice.time;omega,u⟩⟩


/-- On the physical post-comparison tape the mask has a direct
quadratic formula. Only the remaining height h and credit p occur. -/
theorem marker (h p : Nat) :
    let k := Loop.root h
    Stage.mask (.send h p)=true ↔ 0<k ∧ k<Loop.root (h+p) ∧ h=base k+1 := by
  have lo := (Loop.bounds h).1
  have hi := (Loop.bounds (h+p)).2
  have mono : Loop.root h≤Loop.root (h+p) := by
    apply Decidable.byContradiction;intro c
    have := Loop.mono (show Loop.root (h+p)+1≤Loop.root h by omega);omega
  dsimp only
  rw [Stage.mask,Stage.decode,Stage.locate]
  split
  · split
    · simp [Stage.turn] <;> omega
    split
    · simp [Stage.turn] <;> omega
    cases e : (h-base (Loop.root h))/2 <;> simp [Stage.turn] <;> omega
  split <;> simp [Stage.turn] <;> omega

/-- At the next INC both actual registers hold q units. The change
is on the preceding launch's selector, after the previous decrement.
From the changed INC onward both paths are legal ordinary runs. -/
def before : Nat → Stage
  | 0 => .back 0 1
  | q+1 => .move (q+2) q

theorem balanced (x y q : Nat) (g e : Bool) (h : 2*q+2≤gap x y)
    (b : Nat) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let w := 2*q+1
    let z := run (install x y g) (1040*pass x y (before q))
    let r := run (change z (before q).left (padding x y) e) 1036
    let u := result x y g ^^ e
    let p := u ^^ odd w
    current r b=some ⟨.give p,q,q⟩ ∧
    View ⟨.give p,q,q⟩ r ∧
    current (run r 1040) b=some (Two.step program ⟨.give p,q,q⟩) ∧
    (∀ j<w, let t := 1040*((Stage.give q q).left-base (j+1))+4
            current (run r t) b=some (config .branch (u ^^ odd j) (j+1) 0)) ∧
    (detector.eventually r ↔ u=false) := by
  have a : Stage.Legal (gap x y) (before q) := by cases q <;> rw [before,Stage.Legal] <;> omega
  have v : Later (before q) := by cases q <;> simp [Later,before]
  have l : 0<(before q).left := by cases q <;> rw [before,Stage.left] <;> omega
  have k : (before q).next=.give q q := by cases q <;> rfl
  have o := ((enter a v g).respond e l hb).2.2.2.1
  rw [k] at o
  have r := o.read 0 (by decide) (by omega) hb
  rw [run] at r
  have t := o.view
  have n := o.step (by rw [Stage.left];omega)
  have i := n.read 0 (by decide) (by omega) hb
  rw [run] at i
  have f : ∀ u, (Stage.give q q).source (u ^^ odd (Stage.give q q).turns)=
      ⟨.give (u ^^ odd (2*q+1)),q,q⟩ := by
    intro u
    rw [Stage.turns,show q+q+1=2*q+1 by omega,Stage.source]
    cases u ^^ odd (2*q+1) <;> rfl
  have d : ∀ u, (Stage.give q q).next.source (u ^^ odd (Stage.give q q).next.turns)=
      Two.step program ⟨.give (u ^^ odd (2*q+1)),q,q⟩ := by
    intro u
    have aa : Later (Stage.give q q) := by simp [Later]
    have rr := Stage.final_next (.give q q) (u ^^ odd (Stage.give q q).turns)
      (by rw [Stage.left];omega)
    rw [aa.final] at rr
    rw [← aa.next.recover _ _ rr,Stage.turns,show q+q+1=2*q+1 by omega]
    cases q <;> generalize (u ^^ odd _)=b0 <;> cases b0 <;> rfl
  dsimp only
  rw [← f]
  refine ⟨r,t,?_,?_,?_⟩
  · rw [f,← d];exact i
  · intro j p
    have m := Loop.mono (show j+1≤2*q+1 by omega)
    exact (o.branch j (by omega) (by rw [Stage.left,show q+q+1=2*q+1 by omega];omega) hb).1
  simp only [Detector.eventually,o.alarm,exists_eq_left]

end Rule30.Two.RelayAlt
