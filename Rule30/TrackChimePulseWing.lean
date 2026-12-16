import Rule30.TrackChimePulseClock

/-! The western oscillator on the live Octet board has a genuine
vertical period at every sufficiently western site. A signal creates
translated copies. Each copy agrees right up to its crossing, where
one ordinary cell changes iff the source bit is high. -/
namespace Rule30.TrackChime.Pulse
set_option Elab.async false
set_option maxHeartbeats 1400000
variable {x : Row} {j : Int} {t s u : Nat} {b : Bool}

theorem west (g : Octet.Armed x) (d : j≤ -1048576) (s : Nat) :
    run x (s+73400320) j=run x s j := by
  let m := s/1048576
  let r := s%1048576
  have l : s=1048576*m+r := (Nat.div_add_mod s _).symm
  have e := (Octet.visit g (m+70)).base
  rw [Octet.periodic] at e
  rw [show s+73400320=1048576*(m+70)+r by omega,l,run_add,run_add]
  apply light_cone
  intro k _ hi
  have h : k<0 := by unfold r at hi;omega
  exact (e k h).trans ((Octet.visit g m).base k h).symm

def broken (x : Row) (t : Nat) (j : Int) :=
  run x t j ^^ run x (t-73400320) j

def column (t : Nat) (j : Int) (u : Nat) := j+↑t+↑u

theorem before (h : Signal x t j b) (l : s<u) :
    run x (t+s) (column t j u)=run x s (j+↑u) := by
  have p := Ruler.same (a:=j+1) (x:=Ruler.frame x t) (y:=x)
    (fun k v => h.2 k (by omega)) s (j+↑u-↑s) (by omega)
  rw [←Ruler.add,Ruler.frame,Ruler.frame,Int.sub_add_cancel] at p
  rw [column,show j+↑t+↑u=j+↑u-↑s+↑(t+s:Nat) by omega]
  exact p

theorem edge (h : Signal x t j b) (u : Nat) :
    run x (t+u) (column t j u)=(run x u (j+↑u) ^^ b) := by
  rw [column,show j+↑t+↑u=j+↑(t+u:Nat) by omega]
  change Ruler.frame x (t+u) j=(Ruler.frame x u j ^^ b)
  rw [Ruler.add]
  rcases h with ⟨e,p⟩
  cases b with
  | false =>
    rw [Bool.xor_false] at e ⊢
    apply Ruler.same _ u j (Int.le_refl j)
    intro k v
    by_cases l : j=k
    · rw [←l,e]
    exact p k (by omega)
  | true =>
    rw [Bool.xor_true] at e ⊢
    apply Bool.eq_not_of_ne
    exact (Ruler.front (x:=Ruler.frame x t) (y:=x) (j:=j)
      ⟨by rw [e];simp,p⟩ u).1

theorem steady (g : Octet.Armed x) (h : Signal x t j b)
    (d : j+↑u≤ -1048576) (l : 73400320≤s) (v : s<u) :
    broken x (t+s) (column t j u)=false := by
  have k := west g d (s-73400320)
  rw [Nat.sub_add_cancel l] at k
  rw [broken,before h v,show t+s-73400320=t+(s-73400320) by omega,
    before h (by omega),←k,Bool.xor_self]

theorem crossing (g : Octet.Armed x) (h : Signal x t j b)
    (d : j+↑u≤ -1048576) (l : 73400320≤u) :
    broken x (t+u) (column t j u)=b := by
  have k := west g d (u-73400320)
  rw [Nat.sub_add_cancel l] at k
  rw [broken,edge h,show t+u-73400320=t+(u-73400320) by omega,before h (by omega),←k]
  cases run x u (j+↑u) <;> simp

end Rule30.TrackChime.Pulse
