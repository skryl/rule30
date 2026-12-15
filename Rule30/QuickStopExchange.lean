import Rule30.QuickStopStream

/-! Two streams differing in one trial give ordinary rows
differing in just site 4 seven ticks into that cycle. This works
also after earlier positives. The rest of the eastern data must
start identically, and no assumption on its values is needed. -/
namespace Rule30.Quick.Stop

variable {p q : Stream} {x y : Row} {k : Nat}

def Twin (p q : Stream) (k : Nat) := p k≠q k ∧ ∀ i,i≠k → p i=q i

def flip (x : Row) : Row := fun i => if i=4 then !x i else x i

theorem Installed.west (h : Installed p x) (t i : Nat) :
    run x t (-↑i)=ground p t i := by
  let j := t/11
  have e (d : Nat) (l : d≤11) :
      Ready (ground p (11*j+d)) (layer (memory p j) (p j) d) (run x (11*j+d)) := by
    induction d with
    | zero =>
      have f (m b : Bool) : layer m b 0=state m := by cases m <;> cases b <;> rfl
      rw [f]
      exact h.aligned j
    | succ d ih =>
      have a := ih (by omega)
      rw [←reverse] at a
      rw [show schedule p (11*j+d)=drive (p j) d by
        rw [schedule,show (11*j+d)/11=j by omega,show (11*j+d)%11=d by omega]] at a
      exact a.tick (checked _ _ ⟨_,l⟩)
        ((show ∀ v w : Bool, ∀ t : Fin 11,
          (layer v w (t.val+1)).width≤35 by decide +kernel) _ _ ⟨d,l⟩)
  have u := (e (t%11) (by omega)).1 i
  rwa [show 11*j+t%11=t by unfold j;omega] at u

theorem Twin.same (a : Twin p q k) : memory p k=memory q k := by
  have z (j : Nat) (l : j≤k) : memory p j=memory q j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [memory,memory,ih (by omega),a.2 j (by omega)]
  exact z k (by omega)

theorem Twin.future (a : Twin p q k) (i t : Nat) (l : 11*k+6≤t) :
    columnsAt p i t=columnsAt q i t := by
  induction i generalizing t with
  | zero =>
    rw [columnsAt,columnsAt,schedule,schedule]
    by_cases e : t/11=k
    · have g : ∀ m b : Bool,∀ d : Fin 11,6≤d.val → drive m d.val=drive b d.val := by
        decide +kernel
      exact g _ _ ⟨t%11,by omega⟩ (by dsimp;omega)
    rw [a.2 _ e]
  | succ i ih => rw [columnsAt,columnsAt,ih _ (by omega),ih _ l]

theorem Twin.front (a : Twin p q k) (h : Installed p x) (g : Installed q y)
    (z : ∀ i,0<i → x i=y i) (t : Nat) (l : t≤11*k+3) (i : Int) (u : 0<i) :
    run x t i=run y t i := by
  induction t generalizing i with
  | zero => exact z i u
  | succ t ih =>
    have e : run x t 0=run y t 0 := by
      have w := h.pin (t/11) (t%11) (by omega)
      have v := g.pin (t/11) (t%11) (by omega)
      rw [show 11*(t/11)+t%11=t by omega] at w v
      rw [w,v]
      by_cases b : t/11=k
      · have f : ∀ r s : Bool,∀ d : Fin 3,(drive r d.val).1=(drive s d.val).1 := by
          decide +kernel
        exact f _ _ ⟨t%11,by omega⟩
      rw [a.2 _ b]
    rw [run,run,step,step,ih (by omega) i u,ih (by omega) (i+1) (by omega)]
    by_cases v : i=1
    · rw [v,show (1:Int)-1=0 by decide,e]
    rw [ih (by omega) (i-1) (by omega)]

theorem Twin.different (a : Twin p q k) (h : Installed p x) (g : Installed q y)
    (z : ∀ i,0<i → x i=y i) :
    run x (11*k+7) 4≠run y (11*k+7) 4 := by
  have at6 (i : Int) (l : 4≤i) : run x (11*k+6) i=run y (11*k+6) i := by
    rw [show 11*k+6=11*k+3+3 by omega,run_add x (11*k+3),run_add y (11*k+3)]
    exact light_cone (fun i e _ => a.front h g z _ (by omega) i (by omega))
  change localRule (run x (11*k+6) 3) (run x (11*k+6) 4) (run x (11*k+6) 5) ≠
    localRule (run y (11*k+6) 3) (run y (11*k+6) 4) (run y (11*k+6) 5)
  rw [at6 4 (by decide),at6 5 (by decide),h.decision,g.decision,a.same]
  exact (show ∀ m b c d e : Bool,b≠c →
      localRule (m==b) d e≠localRule (m==c) d e by decide) _ _ _ _ _ a.1

theorem Twin.exchange (a : Twin p q k) (h : Installed p x) (g : Installed q y)
    (z : ∀ i,0<i → x i=y i) :
    flip (run x (11*k+7))=run y (11*k+7) := by
  funext i
  by_cases e : i=4
  · subst i
    rw [flip,if_pos rfl]
    exact (show ∀ b c : Bool,b≠c → (!b)=c by decide) _ _ (a.different h g z)
  rw [flip,if_neg e]
  by_cases u : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [h.west,g.west,ground,ground,a.future j _ (by omega)]
  by_cases f : 4<i
  · rw [show 11*k+7=11*k+3+4 by omega,run_add x (11*k+3),run_add y (11*k+3)]
    exact light_cone (fun j l _ => a.front h g z _ (by omega) j (by omega))
  obtain ⟨j,l,rfl⟩ : ∃ j : Nat,j<3 ∧ i=1+↑j := ⟨(i-1).toNat,by omega,by omega⟩
  rw [h.read _ _ _ (by decide) l (Or.inr (Or.inr (by decide))),
    g.read _ _ _ (by decide) l (Or.inr (Or.inr (by decide))),a.same]
  exact (show ∀ m b c : Bool,∀ s : Fin 3,
    (trace m b s.val).testBit 7=(trace m c s.val).testBit 7 by
      decide +kernel) _ _ _ ⟨_,l⟩

end Rule30.Quick.Stop
