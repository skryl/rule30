import Rule30.ForwardBank

/-!
A two-register instruction uses only 110 visible input rays. Within a
register the second bit is overwritten by XOR of both registers. Two
ordinary ticks undo this operation on the same ray. No constraint is
needed on the history outside the window.
-/
namespace Rule30.Twin.Dual.Bank
open RingScan

/-- The active packet, restricted to its own window. -/
structure Window (x : Tape) (i : Nat) (s : Pair) (f : Update) : Prop where
  head : ∃ u, ∀ j<40, x (i+j)=patch u s j
  program : ∃ t, ∀ j<70, x (i+40+j)=attach (compile f) t j

variable {x y : Tape} {i : Nat} {s : Pair} {f : Update}

theorem window_of_entry {t : Tape} (e : Entry x i s (attach (compile f) t)) :
    Window x i s f := ⟨e.register,t,fun j _ => congrFun e.rest j⟩

theorem Window.copy (w : Window x i s f) (h : ∀ j<110,y (i+j)=x (i+j)) :
    Window y i s f := by
  obtain ⟨⟨u,a⟩,t,b⟩ := w
  refine ⟨⟨u,fun j e => (h j (by omega)).trans (a j e)⟩,t,?_⟩
  intro j e
  rw [Nat.add_assoc,h _ (by omega),← Nat.add_assoc]
  exact b j e

theorem Window.read (w : Window x i s f) : ports x i=s := by
  obtain ⟨u,a⟩ := w.head
  rw [ports,a _ (by decide),a _ (by decide)]
  exact read_set _ _ _

theorem Window.expand (w : Window x i s f) :
    ∃ y t, Entry y i s (attach (compile f) t) ∧ ∀ j<i+110,y j=x j := by
  obtain ⟨a,t,b⟩ := w
  let y := put x (i+40) (attach (compile f) t)
  have same (j : Nat) (h : j<i+110) : y j=x j := by
    unfold y put
    split
    · rfl
    have e := b (j-(i+40)) (by omega)
    rw [show i+40+(j-(i+40))=j by omega] at e
    exact e.symm
  refine ⟨y,t,⟨?_,?_⟩,same⟩
  · obtain ⟨u,e⟩ := a
    exact ⟨u,fun j h => (same _ (by omega)).trans (e j h)⟩
  funext j
  unfold y Loop.drop put
  rw [if_neg (by omega),Nat.add_sub_cancel_left]

theorem Window.transfer (w : Window x i s f) :
    ports (passes x 6) (i+70)=f s := by
  obtain ⟨y,t,e,a⟩ := w.expand
  have p := e.transfer.read
  rw [action] at p
  exact (read_ports (n:=i+110) (by omega) (Loop.prefix_equal a 6)).symm.trans p

/- This finite check also covers labels with either or both command
cells replaced. Its four outputs include both neighbors of the XOR gate. -/
set_option maxHeartbeats 3600000 in
theorem gate (q : Triple) (u s : Pair) :
    let h := Loop.walks q (patch u s)
    (h 31).y.bit=(!s.a) ∧ (h 32).y.bit=false ∧
    (h 33).y.bit=(s.a ^^ s.b) ∧ (h 35).y.bit=s.a := by
  rcases q with ⟨x,y,z⟩
  rcases u with ⟨a,b⟩
  rcases s with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases x <;> cases y <;> cases z <;> decide +kernel

theorem Window.mixed (w : Window x i s f) :
    let y := passes x 2
    y (i+30)=(!s.a) ∧ y (i+31)=false ∧
    y (i+32)=(s.a ^^ s.b) ∧ y (i+34)=s.a := by
  obtain ⟨u,e⟩ := w.head
  have a (j : Nat) (h : j<40) :
      passes x 2 (i+j)=(Loop.walks (track x i) (patch u s) (j+1)).y.bit := by
    rw [Loop.previous_bit,Nat.add_assoc]
    exact congrArg (fun t => t.y.bit)
      (Loop.movement x (patch u s) i (j+1) (track x i) rfl (fun k hk => e k (by omega)))
  dsimp only
  rw [a _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide)]
  exact gate _ _ _

theorem executed (D : Nat) (w : Window x i s f) (n : Nat) (a : i+110≤span D (n+1)) :
    let sampleAt (r : Nat) := atTime x (stamp D n r-stamp D n 0)
    let y := sampleAt 2
    let z := sampleAt 6
    ports x i=s ∧ y (i+32)=(s.a ^^ s.b) ∧ y (i+34)=s.a ∧
      ports z (i+70)=f s := by
  have e (r j : Nat) (b : j<span D (n+1)) :
      atTime x (stamp D n r-stamp D n 0) j=passes x r j :=
    elapsed D x (Nat.le_refl _) (by unfold count;omega) b
  dsimp only
  rw [e 2 _ (by omega),e 2 _ (by omega)]
  exact ⟨w.read,w.mixed.2.2.1,w.mixed.2.2.2,
    (read_ports a (e 6)).trans w.transfer⟩

end Rule30.Twin.Dual.Bank
