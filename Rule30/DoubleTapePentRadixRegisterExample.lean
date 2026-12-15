import Rule30.DoubleTapePentRadixRegisterChange
import Rule30.DoubleTapePentRadixFifoExample

/-!
At every occurrence of 01, a change to one serial digit survives
n full returns before use. A tail change empties the queue on use.
A head change selects the intermediate label 1 and empties the
queue on the following step. No detector samples are skipped.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register.Delay.Demo
set_option Elab.async false

abbrev cycle := Example.cycle
def pass (k : Nat) := 2*k+1
def edit (n k : Nat) (m : Bits) := once (block n (pass k)) m
def current (n k : Nat) (m : Bits) := trial cycle n .one (edit n k m)
def installed (n : Nat) := start cycle n .one
def probe (x : Nat → Row) := FiveRead.complete 0 (FiveRead.read x)
def headTick (n k : Nat) := atHead (block n (pass k))
def tailTick (n k : Nat) := atLast (block n (pass k))

theorem label (n k : Nat) : trial cycle n .one quiet (pass k)=2 := by
  rw [unchanged,Example.word,if_neg (by unfold pass;omega)];rfl

theorem word (n k : Nat) :
    stored (program cycle n) Block.one.phase quiet (block n (pass k))=(false,true) := by
  change pins (trial cycle n .one quiet (pass k))=_
  rw [label];rfl

theorem generated (n k : Nat) :
    let x := run (installed n)
    let u := 6566*block n (pass k)
    x (u+545) (-253)=false ∧ x (u+545) (-250)=true ∧
      x (headTick n k) (-256)=false ∧ x (tailTick n k) (-256)=true := by
  have g := sample (program cycle n) Block.one.phase quiet (block n (pass k))
  rw [raw,word] at g
  simp only [unedited] at g
  dsimp only
  rw [installed,built]
  exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.2⟩

theorem silent (n t : Nat) : ¬probe (run (installed n)) t := by
  intro h
  obtain ⟨i,_,a⟩ := (Delay.report cycle n .one t).mp h
  rw [CTS.halted,Example.active] at a
  split at a <;> cases a

theorem delayed (n k : Nat) (m : Bits) (j : Nat) (l : j≤n) :
    let x := splice (installed n) (block n (pass k)) m
    let u := 6566*(block n (pass k)+j)
    x (u+555) (-256)=m.1 ∧ x (u+559) (-256)=(!m.2) := by
  have g := rewrite (program cycle n) Block.one.phase (block n (pass k)) m j
    (fun a w => holds cycle n (pass k) a (by omega))
  rw [word,once_splice] at g
  dsimp only
  rw [installed,built]
  simp only [toggle,Bool.false_xor,Bool.true_xor] at g
  exact ⟨g.1,g.2.1⟩

theorem visible (n k : Nat) (m : Bits) (j : Nat) (l : j<n) (q : State) :
    let x := splice (installed n) (block n (pass k)) m
    FiveRead.complete q (FiveRead.read x) (6566*(block n (pass k)+j)+6069) ↔
      q=kept (m.1,!m.2) := by
  have g := waiting (program cycle n) Block.one.phase (edit n k m) (block n (pass k)) j
    (fun a w => holds cycle n (pass k) a (by omega)) (fun a _ => if_neg (by omega))
  have a := g.2.2.2 q
  rw [edit,injected,word,once_splice] at a
  dsimp only
  rw [installed,built]
  simpa only [toggle,Bool.false_xor,Bool.true_xor] using a

private theorem mono (n : Nat) {i j : Nat} (h : i≤j) : block n i≤block n j :=
  Nat.mul_le_mul_left _ h

theorem before (n k : Nat) (m : Bits) (j : Nat) (l : j≤pass k) :
    current n k m j=(cycle.queue .one j).phase := by
  rw [current,trial,edit,(at_once _ _ _ _ _ (mono n l)).2]
  exact unchanged cycle n .one j

theorem choice (n k : Nat) (m : Bits) :
    current n k m (pass k+1)=result (tag .empty) (m.1,!m.2) := by
  rw [current,advance cycle .one (pass k) (fun _ _ => if_neg (by omega)),edit,
    injected,Example.rule,if_neg (by unfold pass;omega),word]
  simp [toggle]

private theorem propagate (n k : Nat) (m : Bits) (j : Nat) (l : pass k<j)
    (h : current n k m j=0 ∨ current n k m j=1) : current n k m (j+1)=0 := by
  have g := mono n l
  rw [succ] at g
  have a (d : Nat) : edit n k m (block n j+d)=(false,false) := if_neg (by omega)
  rw [current,advance cycle .one j (fun d _ => by rw [Nat.add_assoc];exact a _),
    no_change _ _ _ (block n j) (a 0),stored]
  change result _ (pins (current n k m j))=_
  rcases h with u|u <;> rw [u] <;> cases cycle.rulesAt j <;> rfl

theorem changed (n k : Nat) (m : Bits) (e : m≠(false,false)) (j : Nat) :
    current n k m (j+1)=0 ↔ pass k+(if m.2 then 0 else 1)≤j := by
  by_cases d : j<pass k
  · rw [before n k m _ d,Example.word]
    split <;> exact iff_of_false (by decide) (by omega)
  have g := choice n k m
  have z : current n k m (pass k+1)=if m.2 then 0 else 1 := by
    rw [g]
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> first | rfl | contradiction
  by_cases l : j=pass k
  · rw [l,z]
    cases m.2 <;> simp
  have u (r : Nat) : current n k m (pass k+1+r+1)=0 := by
    induction r with
    | zero =>
      exact propagate _ _ _ _ (by omega) (by rw [Nat.add_zero,z];split <;> simp)
    | succ r ih =>
      rw [←Nat.add_assoc];exact propagate _ _ _ _ (by omega) (.inl ih)
  have w := u (j-(pass k+1))
  rw [Nat.add_sub_of_le (by omega)] at w
  exact iff_of_true w (by split <;> omega)

theorem schedule (n k : Nat) (m : Bits) (e : m≠(false,false)) (t : Nat) :
    probe (splice (installed n) (block n (pass k)) m) t ↔
      ∃ j,t=clock n j ∧ pass k+(if m.2 then 0 else 1)≤j := by
  have g := Delay.schedule cycle n .one (edit n k m) t
  rw [alarm,edit,once_splice] at g
  rw [probe,installed,built,g]
  apply exists_congr;intro j
  exact and_congr_right (fun _ => changed n k m e j)

theorem head (n k t : Nat) :
    probe (flipAt (installed n) (headTick n k)) t ↔
      ∃ j,t=clock n j ∧ pass k+1≤j := by
  have g := schedule n k (true,false) (by decide) t
  rw [same_head] at g;exact g

theorem tail (n k t : Nat) :
    probe (flipAt (installed n) (tailTick n k)) t ↔
      ∃ j,t=clock n j ∧ pass k≤j := by
  have g := schedule n k (false,true) (by decide) t
  rw [same_last] at g;exact g

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register.Delay.Demo
