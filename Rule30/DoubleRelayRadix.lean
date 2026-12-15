import Rule30.DoubleRelayRadixRound

/-!
One correction rule alternates which bit differs in the low
base-four digit of two otherwise equal inputs. A site-7 edit
at an actual zero test switches between the two continuations
without changing either tested register.
-/
namespace Rule30.Two.RelayRadix
open RelayDigit (work low answer slots extent delay period pairTime)
open Feedback.Five (detector)

def spin : Table :=
  ⟨fun v r => (r,v.1 ^^ v.2),fun a => a.1 ^^ a.2⟩

def alter (high : Bool) (a : Digit) : Digit :=
  if high then (!a.1,a.2) else (a.1,!a.2)

theorem changed (b high : Bool) (a : Digit) :
    apply spin b (alter high a)=alter (!high) (apply spin b a) := by
  rcases a with ⟨g,c⟩
  cases b <;> cases high <;> cases g <;> cases c <;> rfl

theorem result (w : Nat) (a : Digit) :
    spin.accept (RelayDigit.evaluate (compile spin) w a)=(spin.accept a ^^ answer w) := by
  induction w using Nat.strongRecOn generalizing a with
  | ind w ih =>
    rw [answer]
    split
    · rename_i l;subst w;rw [(RelayDigit.empty _ _).1,Bool.xor_false]
    rw [(RelayDigit.update _ _ _ (by omega)).1,compiled,ih (w/2) (by omega)]
    have e (b : Bool) : spin.accept (apply spin b a)=(spin.accept a ^^ b) := by
      rcases a with ⟨g,c⟩;cases b <;> cases g <;> cases c <;> rfl
    rw [e,Bool.xor_assoc]

variable {w d i u : Nat} {a : Digit} {high c : Bool} {x y z : Row}

structure Dual (w d : Nat) (a : Digit) (high : Bool) (x y : Row) : Prop where
  left : Active spin w a d x
  right : Active spin w (alter high a) d y

theorem initialPair (w : Nat) (c : Bool) :
    Dual w (RelayDigit.pad (RelayDigit.train (compile spin) (work w))) (true,c) false
      (row spin w (true,c)) (row spin w (true,!c)) :=
  ⟨installed _ _ _,installed _ _ _⟩

theorem Dual.next (v : Dual w d a high x y) (l : 0<w) :
    Dual (w/2) d (apply spin (low w) a) (!high) (run x (period w)) (run y (period w)) := by
  refine ⟨v.left.next l,?_⟩
  rw [← changed];exact v.right.next l

def gap (i j : Nat) := i-j+(j-i)

theorem Dual.amounts (v : Dual w d a high x y) (l : 0<w) :
    let b := alter high a
    View spin (entry w a) x ∧ View spin (entry w b) y ∧
    gap (entry w a).y (entry w b).y=(if high then 2 else 1) ∧
    View spin (tested w a) (run x (pairTime w)) ∧
    View spin (tested w b) (run y (pairTime w)) ∧
    gap (tested w a).y (tested w b).y=(if high then 1 else 0) ∧
    (run x (pairTime w) (site w d)=run y (pairTime w) (site w d) ↔ high=true) := by
  dsimp only
  refine ⟨v.left.entry l,v.right.entry l,?_,(v.left.test l).1,(v.right.test l).1,?_,?_⟩
  · rcases a with ⟨g,c⟩
    cases high <;> cases g <;> cases c <;>
      simp [entry,gap,value,alter,Bool.toNat] <;> omega
  · rcases a with ⟨g,c⟩
    cases high <;> cases g <;> cases c <;>
      simp [tested,quotient,gap,value,alter,Bool.toNat] <;> omega
  rw [(v.left.test l).2,(v.right.test l).2]
  cases high <;> simp [alter]

theorem Dual.outcome (v : Dual w d a high x y) (t : Nat) :
    (detector.fires (run x t) ↔ t=13*extent (work w) d+4 ∧ spin.accept a≠answer w) ∧
    (detector.fires (run y t) ↔ t=13*extent (work w) d+4 ∧ spin.accept a=answer w) := by
  rw [RelayDigit.Active.pulse v.left,RelayDigit.Active.pulse v.right]
  change (_ ∧ spin.accept _=true ↔ _) ∧ (_ ∧ spin.accept _=true ↔ _)
  rw [result,result]
  have e : spin.accept (alter high a)=(!spin.accept a) := by
    rcases a with ⟨g,c⟩;cases g <;> cases c <;> cases high <;> rfl
  rw [e];cases spin.accept a <;> cases answer w <;> simp

inductive Drop (w : Nat) : Nat → Nat → Prop
  | zero : Drop w 0 w
  | next {i u} (p : Drop w i u) (l : 0<u) : Drop w (i+1) (u/2)

theorem Dual.later (v : Dual w d a high x y) (l : Drop w i u) :
    ∃ r, Dual u d r (high ^^ low i) (run x (delay w u)) (run y (delay w u)) := by
  have f : (∃ r, Dual u d r (high ^^ low i) (run x (delay w u)) (run y (delay w u))) ∧
      slots (work u)≤slots (work w) := by
    induction l with
    | zero =>
      rw [show low 0=false from rfl,Bool.xor_false,delay,Nat.sub_self,Nat.mul_zero,run,run]
      exact ⟨⟨a,v⟩,Nat.le_refl _⟩
    | @next i u _ p ih =>
      obtain ⟨⟨r,q⟩,k⟩ := ih
      have g := q.next p
      have s := (RelayDigit.update (compile spin) u r p).2
      have eq : delay w u+period u=delay w (u/2) := by unfold delay period;omega
      have b : (!(high ^^ low i))=(high ^^ low (i+1)) := by
        have c : low (i+1)=(!low i) := by
          apply Bool.eq_iff_iff.mpr;simp [low];omega
        rw [c];cases high <;> cases low i <;> rfl
      rw [← run_add,← run_add,eq,b] at g
      exact ⟨⟨_,g⟩,by omega⟩
  exact f.1

theorem switch (v : Active spin w (true,c) d z) (l : 0<w) :
    let x := run z (pairTime w)
    let y := Recurrent.toggle x (site w d)
    let pc := fun r => test (low w,true) r
    x (site w d)=c ∧ y (site w d)=(!c) ∧
    View spin ⟨pc c,0,2*w+1⟩ x ∧ View spin ⟨pc (!c),0,2*w+1⟩ y ∧
    Dual (w/2) d (apply spin (low w) (true,c)) true (run x 390) (run y 390) := by
  obtain ⟨u,e⟩ := v.test l
  obtain ⟨b,r,a,_⟩ := v.reverse l
  have f (s : Bool) : tested w (true,s)=⟨test (low w,true) s,0,2*w+1⟩ := by
    unfold tested half quotient;cases s <;> simp [value,Bool.toNat] <;> omega
  rw [f] at u r
  refine ⟨e,b,u,r,?_,?_⟩
  · rw [← run_add,show pairTime w+390=period w by unfold pairTime period;omega]
    exact v.next l
  have g := changed (low w) false (true,c)
  change apply spin (low w) (true,!c)=alter true (apply spin (low w) (true,c)) at g
  rw [g] at a
  exact a

theorem reverse (v : Active spin w (true,c) d z) (l : 0<w) (t : Nat) :
    let y := Recurrent.toggle (run z (pairTime w)) (site w d)
    detector.fires (run y t) ↔
      pairTime w+t=13*extent (work w) d+4 ∧ spin.accept (true,c)=answer w := by
  have s := (RelayDigit.update (compile spin) w (true,c) l).2
  have eq : 13*extent (work w) d+4=pairTime w+390+(13*extent (work (w/2)) d+4) := by
    unfold extent pairTime;omega
  dsimp only
  rw [eq]
  by_cases h : t<390
  · exact iff_of_false ((v.reverse l).2.2.2 t h) (by omega)
  have a := ((switch v l).2.2.2.2.outcome (t-390)).2
  rw [← run_add,show 390+(t-390)=t by omega] at a
  have b : spin.accept (apply spin (low w) (true,c))=answer (w/2) ↔
      spin.accept (true,c)=answer w := by
    rw [answer.eq_1 w,dif_neg (by omega)]
    unfold spin apply half;cases low w <;> cases answer (w/2) <;> cases c <;> decide
  rw [a,b];exact and_congr (by omega) Iff.rfl

end Rule30.Two.RelayRadix
