import Rule30.DoubleLiveTransferEditCore
import Rule30.TwoUnaryGate

/-!
Perturb one sensor cell at a decrement test. On every positive
iteration the next test's physical control label changes. At the
turn, X-zero affects the first Y test 130 ticks later. On the final
Y test the terminal label changes, and in the even phase the edit
switches the literal detector word. These are experiments on the
unmodified trajectory's checkpoints, separate from the simulation.
-/
namespace Rule30.Two.Transfer
open Double.Live

private def panel (a : Bool) (f : Train) (r t : Nat) :=
  select a (image f r t 66) (image f r t 67) (image f r t 95)

private def out (p : Bool) :=
  level (fun n => if n=2 then p else true) (fun _ => true)

private def turn (p : Bool) :=
  level (fun n => decide (n%2=0)) (fun n => if n=3 then p else true)

private def back (p q : Bool) : Train := fun k =>
  level (fun n => if n=0 then !p else p) (fun n => if n=0 then true else q) (2+k)

private def edited (p q : Bool) : PC :=
  if q then if p then .addX false else .back false
  else if p then .addX true else .grow

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem outward : ∀ a p : Bool,
    panel a (out p) 185 64=.addX true ∧ image (out p) 185 64 121=p := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem turning : ∀ p : Bool, image (turn p) 251 130 121=(!p) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem home : ∀ a p q : Bool,
    panel a (back p q) 159 (if q then 64 else 57)=edited p q := by decide +kernel

private theorem out_agree (i j n : Nat) (l : n≤185) :
    level (first (i+1) j) (second (i+1) j) (0+n)=out (decide (0<i)) n := by
  have a : first (i+1) j (n/64)=(if n/64=2 then decide (0<i) else true) := by
    rw [first_drain _ _ _ (by omega)]
    split
    · simp only [show n/64≤i+1 ↔ 0<i by omega]
    exact decide_eq_true (by omega)
  have d : second (i+1) j (n/64)=true := by
    rw [second_at,last,decide_eq_true (by omega)]
  simp only [Nat.zero_add,out,level,a,d]

private theorem turn_agree (j n : Nat) (l : n≤251) :
    level (first 0 j) (second 0 j) (0+n)=turn (decide (0<j)) n := by
  have a : first 0 j (n/64)=decide ((n/64)%2=0) := by
    by_cases k : n/64≤1
    · rw [first_drain _ _ _ (by omega)]
      simp only [show n/64≤0 ↔ (n/64)%2=0 by omega]
    obtain ⟨r,u⟩ : ∃ r, n/64=0+2+r := ⟨n/64-2,by omega⟩
    rw [u,first_back]
    simp only [show r<2*(0+j+1) ∧ r%2=0 ↔ (0+2+r)%2=0 by omega]
  have d : second 0 j (n/64)=(if n/64=3 then decide (0<j) else true) := by
    rw [second_at,last]
    split
    · simp only [show n/64≤0+2+(0+j) ↔ 0<j by omega]
    exact decide_eq_true (by omega)
  simp only [Nat.zero_add,turn,level,a,d]

private theorem back_agree (i j n : Nat) (l : n≤159) :
    level (stripe i j) (unary j) (2+n)=back (odd i) (decide (0<j)) n := by
  have a : stripe i j 0=(!odd i) := by
    rw [stripe,odd]
    by_cases e : i%2=1
    · rw [decide_eq_false (by omega),decide_eq_true e];rfl
    rw [decide_eq_true (by omega),decide_eq_false e];rfl
  have d : stripe i j 1=odd i := by
    simp only [stripe,odd,show i+1<2*(i+j+1) ∧ (i+1)%2=0 ↔ i%2=1 by omega]
  have p : unary j 0=true := decide_eq_true (Nat.zero_le _)
  have q : unary j 1=decide (0<j) := rfl
  rcases show (2+n)/64=0 ∨ (2+n)/64=1 ∨ (2+n)/64=2 by omega with z|z|z
  · simp only [back,level,z,a,p];rfl
  · simp only [back,level,z,d,q];rfl
  rw [back,level_high _ _ (by omega) (by omega),level_high _ _ (by omega) (by omega)]

private theorem panel_correct {b c : Train} {x : Row} (h : Fits x b c)
    (d t r : Nat) (s : t≤64) (u : 159≤r)
    (f : Train) (e : ∀ i≤r, level b c (d+i)=f i) :
    control (run (flip (run x d)) t)=panel (run (flip (run x d)) t 0) f r t := by
  rw [control,show (-66:Int)= -↑(66:Nat) by rfl,show (-67:Int)= -↑(67:Nat) by rfl,
    show (-95:Int)= -↑(95:Nat) by rfl,
    echo h d t 66 r (by omega) (by omega) (.inl (by omega)) f e,
    echo h d t 67 r (by omega) (by omega) (.inl (by omega)) f e,
    echo h d t 95 r (by omega) (by omega) (.inl (by omega)) f e]
  rfl

variable {i j : Nat} {x : Row}

/-- A positive X test affects both the label and the operand
of the next X test, even with an arbitrary positive interior. -/
theorem Outward.next_changed (h : Outward (i+1) j x) :
    control (run (flip x) 64)≠control (run x 64) ∧
    run (flip x) 64 (-121)≠run x 64 (-121) := by
  have a := (h.after (n:=1) (by omega)).free
  have q : control (run x 64)=.drain := a.label
  have v : run x 64 (-121)=decide (i=0) := a.live
  have z : control (run (flip x) 64)=.addX true :=
    (panel_correct h.1 0 64 185 (by decide) (by decide) _ (out_agree i j)).trans
      (outward _ _).1
  have g : run (flip x) 64 (-121)=decide (0<i) :=
    (echo h.1 0 64 121 185 (by decide) (by decide) (.inl (by decide))
      _ (out_agree i j)).trans (outward false _).2
  rw [q,v,z,g]
  exact ⟨by decide,by simp;omega⟩

/-- At the turn the same sensor carries the first return operand. -/
theorem Outward.turn_changed (h : Outward 0 j x) :
    run (flip x) 130 (-121)=(!run x 130 (-121)) := by
  have e : run (run x 128) 2 (-121)=(odd 0 ^^ decide (0<j)) := h.turn.free.live
  rw [← run_add] at e
  have v : run x 130 (-121)=decide (0<j) := by
    rw [show 130=128+2 by decide,e,show odd 0=false by decide,Bool.false_xor]
  rw [v]
  exact (echo h.1 0 130 121 251 (by decide) (by decide) (.inr ⟨rfl,by decide⟩)
    _ (turn_agree j)).trans (turning _)

/-- At either Y phase the original test changes the actual next
test label if positive, and the actual terminal label otherwise. -/
theorem Homeward.next_changed (h : Homeward i j x) :
    let t := if 0<j then 64 else 57
    control (run (flip (run x 2)) t)≠control (run (run x 2) t) := by
  have p := panel_correct h.1 2 (if decide (0<j) then 64 else 57) 159
    (by split <;> decide) (by decide) _ (back_agree i j)
  have q := p.trans (home _ _ _)
  simp only [decide_eq_true_eq] at q
  dsimp only
  rw [q,edited]
  by_cases l : 0<j
  · have a := (h.after (n:=1) (by omega)).free.label
    change control (run (run x 64) 2)=.back (odd (i+1)) at a
    rw [← run_add,odd_next] at a
    rw [if_pos l,decide_eq_true l,← run_add,show 2+64=64+2 by decide,a]
    cases odd i <;> decide
  have z : j=0 := by omega
  subst j
  have r := h.free
  have u := (r.instruction (by simp [stopped,program])).2.2.1.label
  have d : run x 2 (-121)=(odd i ^^ decide (0<0)) := r.live
  simp only [cue,r.label,follow,d,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor,
    step,program] at u
  rw [if_neg (by decide : ¬0<0),decide_eq_false (by decide : ¬0<0)]
  change control (run (run x 2) 57)=(if odd i then .grow else .stop) at u
  rw [u]
  cases odd i <;> decide

/-- An even Y test supplies the bit distinguishing the two literal
words. Overriding that one cell determines the report and excludes
any earlier hit, even on a positive iteration of the loop. -/
theorem Homeward.forced (h : Homeward i j x) (p : odd i=false)
    (v y : Bool) (t : Nat) (l : t≤57) :
    (detector y).fires (run (Unary.setY (run x 2) v) t) ↔ t=57 ∧ v=y := by
  have g : i%2=0 := by simp [odd] at p;omega
  have a : stripe i j 0=true := decide_eq_true (by omega)
  have b : stripe i j 1=false := decide_eq_false (by omega)
  have c : unary j 0=true := decide_eq_true (Nat.zero_le _)
  have d := h.1.levels a c
  rw [b] at d
  have e : Unary.setX x true=x := by
    funext z
    rw [Unary.setX]
    split
    · rename_i k
      rcases k with rfl|rfl
      · exact d.1.symm
      exact d.2.2.1.symm
    rfl
  have w := Unary.forced h.1 a c true v y t l
  rw [Unary.drive,e] at w
  simpa only [true_and] using w

theorem Homeward.switched (h : Homeward i j x) (p : odd i=false) :
    (detector false).fires (run (flip (run x 2)) 57) ↔
      ¬(detector false).fires (run (run x 2) 57) := by
  let v := run x 2 (-121)
  have a : Unary.setY (run x 2) v=run x 2 := by
    funext z
    rw [Unary.setY]
    split
    · subst z;rfl
    rfl
  have b : Unary.setY (run x 2) (!v)=flip (run x 2) := by
    funext z
    rw [Unary.setY,flip]
    split
    · subst z
      rw [decide_eq_true rfl,Bool.xor_true]
    rename_i g
    rw [decide_eq_false g,Bool.xor_false]
  have r := h.forced p v false 57 (by decide)
  have q := h.forced p (!v) false 57 (by decide)
  rw [a] at r
  rw [b] at q
  rw [r,q]
  cases v <;> decide

end Rule30.Two.Transfer
