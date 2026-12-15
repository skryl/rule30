import Rule30.DoubleTapeQuadGateTail

/-!
Any finite sequence of four-state payloads, with a test before
each payload. The stationary controller resumes after a match.
No state or report time is supplied to the tape constructor.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
set_option Elab.async false

abbrev Schedule := Nat → Probe

def build (k : Nat) (p : Stream) (r : Schedule) (i : Nat) : Nat → Row
  | 0 => cap k
  | n+1 => mount k (r i) ((p i).make (build k p r (i+1) n))

def floor (k : Nat) (p : Stream) (r : Schedule) (n i : Nat) :=
  build k p r i (n-i)
def input (k : Nat) (p : Stream) (r : Schedule) (n : Nat) (s : State) : Row := fun j =>
  if j< -2 then floor k p r n 0 (j+2) else Quad.select (seed 3) s j
def period (k : Nat) (p : Stream) (i : Nat) := delay k+(p i).period
def clock (k : Nat) (p : Stream) : Nat → Nat
  | 0 => 0
  | i+1 => clock k p i+period k p i

def Fits (k : Nat) (p : Stream) (n : Nat) :=
  2≤k ∧ ∀ i<n, (p i).period≤6660*k-9989

def Ready (k : Nat) (p : Stream) (r : Schedule) (n i : Nat) (x : Row) (s : State) :=
  Down x (floor k p r n i) ∧ Mode x s

variable {k i n t : Nat} {p : Stream} {r : Schedule} {x : Row} {s : State}

theorem loaded (k : Nat) (p : Stream) (r : Schedule) (n : Nat) (s : State) :
    Ready k p r n 0 (input k p r n s) s := by
  refine ⟨?_,((seed_ready 3).select s).copy fun _ _ => if_neg (by omega)⟩
  intro j hi
  rw [shift,input,if_pos (by omega),show j+ -2+2=j by omega]

theorem Ready.launch (a : Ready k p r n i x s) (l : i<n) :
    Window k (r i) x s ∧
    Down (run x (delay k)) ((p i).make (floor k p r n (i+1))) ∧
    Mode (run x (delay k)) s := by
  have d := a.1
  rw [floor,show n-i=n-(i+1)+1 by omega,build] at d
  exact issue d a.2

theorem Ready.send (a : Ready k p r n i x s) (l : i<n) :
    (p i).Trace (run x (delay k)) s ∧
      Ready k p r n (i+1) (run x (period k p i)) ((p i).next s) := by
  rw [period,run_add]
  exact Loop.send (p:=p i) (a.launch l).2.1 (a.launch l).2.2

theorem Ready.end (a : Ready k p r n n x s) : Down x (cap k) := by
  have d := a.1
  rwa [floor,Nat.sub_self,build] at d

theorem Ready.window (a : Ready k p r n i x s) (l : i≤n) :
    ∃ b, Window k b x s := by
  by_cases h : i<n
  · exact ⟨_,(a.launch h).1⟩
  rw [show i=n by omega] at a
  exact ⟨quiet,(terminal a.end a.2).1⟩

theorem Ready.read (a : Ready k p r n i x s) (l : i<n) (h : Fits k p n)
    (lt : t<period k p i) :
    (alarm (2*k)).fires (run x t) ↔ t=3330 ∧ (r i).enabled=true ∧ s=(r i).target := by
  obtain ⟨_,b⟩ := (a.send l).2.window l
  have u := h.2 i l
  have v := h.1
  exact (a.launch l).1.exact b (by omega) (by unfold period delay;omega) lt

theorem execute (k : Nat) (p : Stream) (r : Schedule) (n : Nat) (s : State) (l : i≤n) :
    Ready k p r n i (run (input k p r n s) (clock k p i)) (Stream.state p s i) := by
  induction i with
  | zero => exact loaded _ _ _ _ _
  | succ i ih =>
    rw [clock,run_add,Stream.state]
    exact ((ih (by omega)).send l).2

theorem region (k : Nat) (p : Stream) (l : t<clock k p n) :
    ∃ i, i<n ∧ clock k p i≤t ∧ t<clock k p i+period k p i := by
  induction n with
  | zero => rw [clock] at l;omega
  | succ n ih =>
    rw [clock] at l
    by_cases e : t<clock k p n
    · obtain ⟨i,a,b⟩ := ih e
      exact ⟨i,by omega,b⟩
    exact ⟨n,by omega,by omega,l⟩

theorem exact_time (h : Fits k p n) (r : Schedule) (s : State) (t : Nat) :
    (alarm (2*k)).fires (run (input k p r n s) t) ↔
      ∃ i, i<n ∧ t=clock k p i+3330 ∧ (r i).enabled=true ∧
        Stream.state p s i=(r i).target := by
  constructor
  · intro e
    by_cases l : t<clock k p n
    · obtain ⟨i,a,b,c⟩ := region k p l
      have q := (execute k p r n s (Nat.le_of_lt a)).read a h
        (by omega : t-clock k p i<period k p i)
      rw [←run_add,show clock k p i+(t-clock k p i)=t by omega] at q
      obtain ⟨w,z⟩ := q.mp e
      exact ⟨i,a,by omega,z⟩
    have f := execute k p r n s (Nat.le_refl n)
    rw [show t=clock k p n+(t-clock k p n) by omega,run_add] at e
    exact False.elim (silent f.end f.2 h.1 _ e)
  rintro ⟨i,a,rfl,b,c⟩
  rw [run_add]
  exact ((execute k p r n s (Nat.le_of_lt a)).read a h (by unfold period delay;omega)).mpr
    ⟨rfl,b,c⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
