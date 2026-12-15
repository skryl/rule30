import Rule30.QuickStopTripwirePulseClock

/-! The intervention is one horizontal four-cell word. It is
enough to leave the west intact and let Rule 30 run afterwards. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Pulse

def patch (x : Row) (a : Nat) (z : Row) (i : Nat) :=
  if i<a then run x i else run z (i-a)

def Response (y : Nat → Row) (j : Nat) :=
  state (pins (y (22*j)))=.one ∧ select (pins (y (22*j)))=.eleven ∧
  state (pins (y (22*j+11)))=.eleven ∧
  ∃k s, Plan (y (22*j+22)) k s ∧ Clock y (22*j+delay k s)

variable {x z : Row} {j t i : Nat}

theorem ready (a : Board x) (h : ∀r<j+3,stop x r=false) (l : t<22) :
    ¬Packet (run x (22*j+t)) ∧
    ∀z, Receives (run x (22*j+t)) z → At 1 t z := by
  have g := Window.prepared a (j:=j) (fun i v => h _ (by omega))
  have e := Window.prepared a (j:=j+1) (fun i v => h _ (by omega))
  rw [Nat.mul_succ,run_add] at e
  rw [run_add]
  exact eligible g e l

theorem during (l : t≤i) (v : i≤22) (r : At 1 t z) :
    At 1 i (patch x (22*j+t) z (22*j+i)) := by
  have u := flow r (by decide) (k:=i-t) (by change _≤22;omega)
  rw [show t+(i-t)=i by omega] at u
  rw [patch,if_neg (by omega),show 22*j+i-(22*j+t)=i-t by omega]
  exact u

private theorem first (a : Board x) (h : ∀r<j+3,stop x r=false)
    (s : Receives (run x (22*j+t)) z) :
    state (pins (patch x (22*j+t) z (22*j)))=.one ∧
    select (pins (patch x (22*j+t) z (22*j)))=.eleven := by
  have g := ((a.waiting h).2 j (by omega)).1.2
  have e := h j (by omega)
  simp only [stop,decide_eq_false_iff_not,Decidable.not_not,choice] at e
  rw [row,show 11*(2*j)=22*j by omega] at g e
  cases t with
  | succ t => rw [patch,if_pos (by omega)];exact ⟨g,e⟩
  | zero =>
    rw [Nat.add_zero] at s
    rw [Nat.add_zero,patch,if_neg (by omega),Nat.sub_self]
    change state (pins z)=.one ∧ select (pins z)=.eleven
    have f (i : Nat) (v : i≤27) : pins z i=pins (run x (22*j)) i := s.1 _ (by omega)
    unfold state select
    rw [f 10 (by decide),f 14 (by decide),f 19 (by decide),
      f 21 (by decide),f 16 (by decide),f 24 (by decide),f 25 (by decide)]
    exact ⟨g,e⟩

theorem asynchronous (a : Board x) (h : ∀r<j+3,stop x r=false) (l : t<22)
    (s : Receives (run x (22*j+t)) z) : Response (patch x (22*j+t) z) j := by
  let y := patch x (22*j+t) z
  have r := (ready a h l).2 z s
  have p : At 1 22 (y (22*j+22)) := during (by omega) (by decide) r
  have m := depart p
  obtain ⟨k,b,u⟩ := m.plan
  obtain ⟨g,e⟩ := first a h s
  refine ⟨g,e,?_,k,b,u,?_⟩
  · by_cases v : t≤11
    · exact (active (during (x:=x) (j:=j) v (by decide) r) (by decide)).2 rfl
    rw [patch,if_pos (by omega),show 22*j+11=11*(2*j+1) by omega]
    exact ((a.waiting h).2 j (by omega)).2.2
  have before (i : Nat) (v : i<22*j+22) : y i 3=idle i := by
    by_cases b : i<22*j+t
    · rw [show y i=run x i by rw [show y=patch x (22*j+t) z from rfl,patch,if_pos b]]
      exact a.armed.through (k:=2*(j+3)) (fun i w => a.before h i (by omega)) (by omega)
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show 22*j≤i by omega)
    rw [show idle (22*j+q)=idle q by unfold idle;rw [show (22*j+q)%11=q%11 by omega]]
    exact (active (during (x:=x) (j:=j) (i:=q) (by omega) (by omega) r) (by omega)).1
  have suffix (i : Nat) : y (22*j+22+i)=run (y (22*j+22)) i := by
    unfold y patch
    rw [if_neg (by omega),if_neg (by omega),←run_add,
      show 22*j+22+i-(22*j+t)=22*j+22-(22*j+t)+i by omega]
  rw [delay,←Nat.add_assoc]
  exact clock (by omega) before suffix m.1 u.2.2.2

end Rule30.Quick.Stop.Free.Tripwire.Pulse
