import Rule30.HiddenTileDrumHigh

/-! A stationary input at site thirteen. Before the first genuine
opening, one earlier high on the same site is physically masked. -/
namespace Rule30.HiddenTile.Drum

def date (m : Nat) := 91*m+87
def start (m : Nat) := 13*m+26

variable {x : Row} {m t : Nat} {j : Int}

theorem State.travel (h : State x j 0) (k : Nat) :
    State (run x (7*k)) (j-↑k) 0 := by
  induction k with
  | zero => simpa [run]
  | succ k ih =>
    rw [show 7*(k+1)=7*k+7 by omega,run_add,
      show j-↑(k+1)=j-↑k-1 by omega]
    exact ih.slide

theorem State.seen (h : State x (start m) 0) (t : Nat) :
    State (run x t) (↑(start m)-↑(t/7)) (t%7) := by
  have v := (h.travel (t/7)).hold (q:=t%7) (by omega)
  rwa [←run_add,show 7*(t/7)+t%7=t by omega] at v

theorem cold2 : ∀ q : Fin 7, ∀ a, front q.val a (-3)=lane q.val (-3) :=
  by decide +kernel

theorem cold3 : ∀ q : Fin 4, ∀ a, front q.val a (-2)=lane q.val (-2) :=
  by decide +kernel

theorem covered (h : State x (start m) 0) (l : t≤date m) :
    Before (run x t) (field t) 13 := by
  obtain ⟨a,p⟩ := h.seen t
  intro i hi
  unfold date at l
  unfold start at p
  rw [p _ (by omega),field,repeatLane (t%7) (i:=i+↑(t/7))
    (j:=i-(↑(13*m+26)-↑(t/7))) (by omega)]
  let z := i-((↑(13*m+26):Int)-↑(t/7))
  change front _ a z=lane _ z
  by_cases b : z< -3
  · rw [front,if_pos b]
  by_cases c : z= -3
  · rw [c];exact cold2 ⟨_,by omega⟩ a
  have q : z= -2 := by unfold z at *;omega
  rw [q]
  exact cold3 ⟨_,by unfold z at *;omega⟩ a

theorem waiting (h : State x (start m) 0) : Until x (fixed 13) (date m) := by
  refine ⟨covered h (t:=0) (by omega),?_⟩
  intro t lt
  have p := covered h (t:=t) (by omega)
  have s := covered h (t:=t+1) lt 12 (by decide)
  rw [run,←advance,step,step,p _ (by decide),p _ (by decide),localRule,localRule] at s
  refine ⟨by unfold fixed;omega,?_,fun z => (Int.lt_irrefl _ z).elim⟩
  intro _ g
  change field t 12=false at g
  rw [g] at s
  simpa using s

theorem received (h : State x (start m) 0) : run x (date m) 13=true := by
  obtain ⟨a,p⟩ := h.seen (date m)
  rw [show date m%7=3 by unfold date;omega,
    show (↑(start m):Int)-↑(date m/7)=14 by unfold start date;omega] at p
  rw [p _ (by decide)]
  cases a <;> decide

theorem phase (m : Nat) :
    field (date m) 12=false ∧ field (date m) 13=false := by
  rw [field,field,show date m%7=3 by unfold date;omega,
    repeatLane 3 (i:=12+↑(date m/7)) (j:= -2) (by unfold date;omega),
    repeatLane 3 (i:=13+↑(date m/7)) (j:= -1) (by unfold date;omega)]
  decide

theorem blocked (h : State x (start m) 0) : ¬pass x (fixed 13) (date m) := by
  intro q
  have r : run x (date m) 13=field (date m) 13 :=
    q.2.1 (Int.le_refl _) (phase m).1
  rw [received h,(phase m).2] at r
  contradiction

theorem works (h : State x (start m) 0) : Ready x 13 := by
  refine ⟨(waiting h).1,?_⟩
  intro t u g p
  have e : t=date m := by
    by_cases l : t<date m
    · exact False.elim (p (((waiting h).2 t l).2.1 (Int.le_refl _) g))
    by_cases r : date m<t
    · exact False.elim (blocked h (u.2 _ r))
    omega
  rw [e];unfold date;omega

theorem masked (h : State x (start m) 0) :
    run x (date m-2) 12=true ∧ run x (date m-2) 13=true ∧
    field (date m-2) 13=false ∧ run x (date m) 12=false := by
  obtain ⟨a,p⟩ := h.seen (date m-2)
  rw [show (date m-2)%7=1 by unfold date;omega,
    show (↑(start m):Int)-↑((date m-2)/7)=14 by unfold start date;omega] at p
  rw [p _ (by decide),p _ (by decide),field,
    show (date m-2)%7=1 by unfold date;omega,
    repeatLane 1 (i:=13+↑((date m-2)/7)) (j:= -1) (by unfold date;omega),
    covered h (Nat.le_refl _) _ (by decide),(phase m).1]
  cases a <;> decide

end Rule30.HiddenTile.Drum
