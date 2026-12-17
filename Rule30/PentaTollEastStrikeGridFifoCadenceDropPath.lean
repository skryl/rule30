import Rule30.PentaTollEastStrikeGridFifoCadenceDrop

/-! A monotone causal address calculated with two floor logarithms.
A short delay inside each base-four block selects the exact date of
the one-tick pause. Two observed marks determine the recording's
absolute origin. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1400

def power (m : Nat) := 2*m+4
def base (m : Nat) := 2^power m
def phase (m : Nat) := 2^m.log2
def pause (m : Nat) := base m+phase m+11
def index (t : Nat) := (t.log2-4)/2
def depth (t : Nat) := let m := index t; if t<pause m then m-1 else m
def site (t : Nat) : Int := (t:Int)-↑(depth t)
def move (t : Nat) : Int := -↑(depth t)
def trace (x : Row) := Needle.sample move x

theorem growth (m : Nat) : base (m+1)=4*base m := by
  rw [base,base,show power (m+1)=2+power m by unfold power;omega,Nat.pow_add]

theorem positive (m : Nat) : 16≤base m :=
  Nat.pow_le_pow_right (by decide : 0<2) (show 4≤power m by unfold power;omega)

theorem inside (m : Nat) : m+16≤base m ∧ base m<pause m ∧ pause m<2*base m := by
  have u : m+16≤base m := by
    induction m with
    | zero => exact positive 0
    | succ m ih => rw [growth];omega
  have v : phase m≤m+1 := by
    by_cases z : m=0
    · rw [z];simp [phase,Nat.log2]
    exact Nat.le_succ_of_le (Nat.log2_self_le z)
  unfold pause
  omega

theorem spaced (m : Nat) : 2*pause m≤pause (m+1) := by
  have b := (inside m).2.2
  have a := (inside (m+1)).2.1
  rw [growth] at a
  omega

theorem far {m n : Nat} (h : m<n) : 2*pause m≤pause n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e := spaced n
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
    · exact e
    have := ih l
    omega

theorem frame (t m : Nat) (l : 0<m) : m≤index t ↔ base m≤t := by
  by_cases z : t=0
  · rw [z,show index 0=0 by simp [index,Nat.log2]]
    have := positive m
    omega
  rw [base,←Nat.le_log2 z,index,power]
  omega

theorem reached (t m : Nat) (l : 0<m) : m≤depth t ↔ pause m≤t := by
  have e := frame t m l
  have u := (inside m).2.1
  rcases Nat.lt_trichotomy (index t) m with q|q|q
  · unfold depth
    dsimp only
    split <;> omega
  · rw [depth,q]
    split <;> omega
  have b := (frame t (m+1) (by omega)).mp (by omega)
  have a := (inside m).2.2
  rw [growth] at b
  unfold depth
  dsimp only
  split <;> omega

theorem current (t m : Nat) (l : pause m≤t) (u : t<pause (m+1)) : depth t=m := by
  have a := reached t (m+1) (by omega)
  by_cases z : 0<m
  · have b := (reached t m z).mpr l
    omega
  omega

theorem progress (t : Nat) : depth t≤depth (t+1) ∧ depth (t+1)≤depth t+1 := by
  let m := depth t
  have a : t<pause (m+1) := by have := reached t (m+1) (by omega);unfold m at *;omega
  have u : t+1<pause (m+1+1) := by
    have := spaced (m+1)
    omega
  have b := reached (t+1) (m+1+1) (by omega)
  by_cases z : 0<m
  · have q := (reached t m z).mp (Nat.le_refl _)
    have e := (reached (t+1) m z).mpr (by omega)
    unfold m at *
    omega
  unfold m at *
  omega

theorem speed (t : Nat) : site t≤site (t+1) ∧ site (t+1)≤site t+1 := by
  have := progress t
  unfold site
  omega

theorem jump (t : Nat) (h : Needle.jump move t) : ∃m,0<m ∧ t=pause m := by
  have b : 0<t := by
    by_cases z : t=0
    · exact False.elim (h (by rw [z]))
    omega
  obtain ⟨e,u⟩ := progress (t-1)
  rw [Nat.sub_add_cancel b] at e u
  unfold Needle.jump move at h
  have g : 0<depth t := by omega
  have := (reached t _ g).mp (Nat.le_refl _)
  have := reached (t-1) _ g
  exact ⟨_,g,by omega⟩

theorem forced (x : Row) (t : Nat) (h : seen (trace x) t) :
    ∃m,0<m ∧ t+4=pause m := by
  obtain ⟨⟨u,l,r,a⟩,⟨v,b,d,c⟩⟩ := twice move x t h
  obtain ⟨i,f,p⟩ := jump u a
  obtain ⟨j,g,q⟩ := jump v c
  have z := inside i
  have w := inside j
  rcases Nat.lt_trichotomy i j with e|e|e
  · have := far e
    omega
  · subst j
    exact ⟨i,f,by omega⟩
  have := far e
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
