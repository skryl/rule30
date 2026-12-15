import Rule30.CompassBellApertureSevenOctoWires

/-!
At every moving read, the three generated bits select three ordered
active binary appendant instructions of one fixed cyclic tag program.
All of these instructions occur after consumption of the initial tape.
-/
namespace Rule30.Watched.Control.Seven.Edge.Octo

def source (N : Nat) (g : Gate) (s : State) :=
  Anchor.begin (initial N g s) (size N) (N+2)

def offset (N n : Nat) (p : Port) := position (N-n) p-1
def launch (N : Nat) (s : State) (t : Nat → Nat) (n : Nat) (p : Port) :=
  Anchor.index (size N) (N+2) t (time n) (offset N n p) (signal s p)

theorem positions (p : Port) : 17≤position 0 p ∧ position 0 p≤21 := by decide +revert +kernel
theorem ordered (p q : Port) : p<q → position 0 p<position 0 q := by decide +revert +kernel

theorem offsetEq (N n : Nat) (p : Port) :
    offset N n p=15*(N-n)+position 0 p-1 := by simp [offset,position]

variable {N : Nat} {g : Gate} {s : State} {t : Nat → Nat}

def Schedule (N : Nat) (g : Gate) (s : State) (t : Nat → Nat) :=
  Anchor.Timeline (initial N g s) (size N) (N+2) (time N+1) t

theorem instructions (h : Schedule N g s t) (n : Nat) (l : 6≤n) (v : n≤N) (p : Port) :
    let j := launch N s t n p
    t (time n)≤j ∧ j<t (time n+1) ∧ (source N g s).tape.length≤j ∧
      Anchor.Fires 129 (Scan.binary (signal s p) false)
        (iterateSource CTS.next (source N g s) j) := by
  have a := positions p
  have b := offsetEq N n p
  have r := Anchor.Timeline.read h (d:=time n) (by unfold time;omega) (by unfold time;omega)
    (offset N n p) (by omega) (by unfold Anchor.width;omega)
  have e : (1+↑(offset N n p):Int)=↑(position (N-n) p) := by unfold offset at *;omega
  have q : Edge.phase (time n)=Edge.phase 129 := Fin.ext (by simp only [Edge.phase,time];omega)
  dsimp only at r
  rw [e,recurrent l v] at r
  exact ⟨r.1,r.2.1,r.2.2.1,by
    simpa only [Anchor.Fires,ScanHead.address,ScanHead.symbol,q] using r.2.2.2⟩

theorem inOrder (h : Schedule N g s t) (n m : Nat) (w : 6≤n) (v : n≤N) (u : m≤N)
    (p q : Port) (e : n<m ∨ n=m ∧ p<q) :
    launch N s t n p<launch N s t m q := by
  rcases e with r|⟨rfl,r⟩
  · exact Nat.lt_of_lt_of_le (instructions h n w v p).2.1
      (Nat.le_trans (Anchor.Timeline.mono h (show time n+1≤time m by unfold time;omega)
        (by unfold time;omega)) (instructions h m (by omega) u q).1)
  have k := Edge.reader.small (ScanHead.symbol (time n) (Scan.binary (signal s p) false))
  rw [show Edge.reader.base=423 by decide +kernel] at k
  have a := ordered p q r
  have b := positions p
  rw [launch,launch,Anchor.index,Anchor.index,offsetEq,offsetEq]
  unfold ScanHead.relative
  omega

def Executed (N : Nat) (g : Gate) (s : State) :=
  ∃ j : Nat → Port → Nat,
    (∀ n,6≤n → n≤N → ∀ p,
      (source N g s).tape.length≤j n p ∧
      Anchor.Fires 129 (Scan.binary (signal s p) false)
        (iterateSource CTS.next (source N g s) (j n p)) ∧
      ∀ i≤j n p,¬Anchor.table.Mark (iterateSource CTS.next (source N g s) i)) ∧
    (∀ n m,6≤n → n≤N → m≤N → ∀ p q,n<m ∨ n=m ∧ p<q → j n p<j m q)

theorem silence (u : 6≤N) (g : Gate) (s : State) :
    ∀ i<time N+1,¬alarm.fires (run (initial N g s) i) := by
  have h := ordinary u g s
  intro i v
  rw [Result] at h
  split at h
  · exact h.2 i (by omega)
  exact fun e => h ⟨i,e⟩

theorem generated (u : 6≤N) (g : Gate) (s : State) : Executed N g s := by
  obtain ⟨t,x,h,_,e⟩ := Anchor.timeline (supported N g s) (time N+1) (silence u g s)
  refine ⟨launch N s t,?_,fun n m a b c p q z => inOrder h n m a b c p q z⟩
  intro n l v p
  obtain ⟨_,w,c,b⟩ := instructions h n l v p
  refine ⟨c,b,?_⟩
  intro i r
  exact e.avoid (Nat.lt_of_le_of_lt r (Nat.lt_of_lt_of_le w
    (h.mono (by unfold time;omega) (Nat.le_refl _))))

theorem active (u : 6≤N) (g : Gate) (s : State) :
    (Anchor.reports (source N g s) ↔ eval g s=true) ∧
    (eval g s=false → Anchor.alive (source N g s)) := by
  have w := ordinary u g s
  refine ⟨(Anchor.exact (supported N g s)).symm.trans (Anchor.answer w),?_⟩
  intro h
  rw [h] at w
  exact Anchor.running (supported N g s) w

end Rule30.Watched.Control.Seven.Edge.Octo
