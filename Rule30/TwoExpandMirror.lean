import Rule30.TwoExpandTravel

/-! At four times the magnitude, a pulse at the controller launches
to the right. Its first mirror contact is exactly n sites away. -/
namespace Rule30.Two.Expand.Echo.Line
variable {Q : Type} {a : Q → Order Q} {s : State Q} {q : Q} {n t u : Nat}

def initial (s : State Q) := scene s.1 0 (-(↑(4*s.2:Nat))) .start
def arrival (s : State Q) (z : Pulse) := scene s.1 (4*s.2) 0 z

theorem last (a : Q → Order Q) (x : World Q) (k : Nat) :
    iterateSource (update a) x (k+1)=update a (iterateSource (update a) x k) := by
  rw [add];rfl

theorem startup (a : Q → Order Q) (s : State Q) (i : Nat) (l : i≤4*s.2) :
    iterateSource (update a) (initial s) i=scene s.1 i ((i:Int)-↑(4*s.2:Nat)) .start := by
  induction i with
  | zero => simp [iterateSource,initial]
  | succ i ih =>
    rw [last,ih (by omega),east _ _ _ _ _ (by omega) (Or.inl rfl)]
    congr 1;omega

theorem boot (a : Q → Order Q) (s : State Q) :
    iterateSource (update a) (initial s) (4*s.2)=arrival s .start ∧
    ∀ i, i<4*s.2 → ¬alarm a (iterateSource (update a) (initial s) i) := by
  constructor
  · rw [startup _ _ _ (Nat.le_refl _),Int.sub_self];rfl
  intro i l
  rw [startup _ _ _ (by omega),fires]
  omega

def route (a : Q → Order Q) (s : State Q) := speed (a s.1) (4*s.2)

theorem outward (h : ¬done a s) (z : Pulse) (i : Nat) (l : 0<i) (u : i≤s.2) :
    iterateSource (update a) (arrival s z) i=
      scene (tick a s).1 (4*s.2+i) i (.out (route a s)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i=0
    · subst i
      rw [arrival,iterateSource,iterateSource,depart _ _ _ _ h,(Echo.run h).1];rfl
    rw [last,ih (by omega) (by omega),east _ _ _ _ _ (by omega)
      (Or.inr ⟨⟨_,rfl⟩,by unfold ruler;omega⟩)]
    rfl

theorem full (v : Speed) (n : Nat) : distance v (span v n)=n := by
  cases v <;> simp only [distance,span] <;> omega

theorem unfinished (v : Speed) (n i : Nat) (l : i<span v n) : distance v i<n := by
  cases v <;> simp only [distance,span] at * <;> omega

theorem roll (v : Speed) (i : Nat) :
    (if distance v (beat i).val<distance v ((beat i).val+1) then Dir.west else .stay).dx=
      (distance v i:Int)-↑(distance v (i+1)) := by
  have plus (j : Nat) :
      distance v (15+j)=distance v 15+distance v j := by
    cases v <;> simp only [distance] <;> omega
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases b : i<15
    · cases v <;> simp only [distance,beat,Nat.mod_eq_of_lt b] <;>
        split <;> simp only [Dir.dx] <;> omega
    have u := ih (i-15) (by omega)
    have w : beat i=beat (i-15) := by apply Fin.ext;simp only [beat];omega
    rw [w,u,show i=15+(i-15) by omega,plus,Nat.add_assoc,plus,
      show 15+(i-15)-15=i-15 by omega]
    omega

def cargo (v : Speed) (i : Nat) := if i=0 then Pulse.out v else .back v (beat i)
def incoming (q : Q) (v : Speed) (n i : Nat) :=
  scene q (5*n+i) ((n:Int)-↑(distance v i)) (cargo v i)

theorem west (a : Q → Order Q) (q : Q) (v : Speed) (n i : Nat) (u : i<span v n) :
    update a (incoming q v n i)=incoming q v n (i+1) := by
  have l := unfinished v n i u
  let x := (n:Int)-↑(distance v i)
  have e : x≠0 := by unfold x;omega
  have h : send a ((incoming q v n i).read x)=some (returning v (beat i)) := by
    by_cases y : i=0
    · have c : x=ruler (5*n+i) := by
        unfold ruler x;subst i;cases v <;> simp only [distance] <;> omega
      change send a ((scene q _ x _).read x)=_
      simp [send,World.read,scene,point,e,cargo,y,show x=ruler (5*n) by simpa [y] using c,
        show ruler (5*n)≠0 by unfold ruler;omega]
      rfl
    change send a ((scene q (5*n+i) x (cargo v i)).read x)=_
    simp [send,World.read,scene,point,e,cargo,y]
  have g := travel a q (5*n+i) x (cargo v i)
    (d:=(returning v (beat i)).1) (u:=(returning v (beat i)).2) h
  rw [if_neg e] at g
  unfold incoming
  simp only [returning,beat_succ,roll] at g
  rw [show (n:Int)-↑(distance v i)=x from rfl,g]
  simp only [cargo,Nat.succ_ne_zero,if_false]
  congr 1;unfold x;omega

end Rule30.Two.Expand.Echo.Line
