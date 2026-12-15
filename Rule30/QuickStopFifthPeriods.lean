import Rule30.QuickStopFifthResult

/-! Three adjacent sampling phases impose incompatible conditions
on a triple of observations after latching. Consequently any later
period must be a multiple of eleven, and at least twenty-two. -/
namespace Rule30.Quick.Stop.Fifth

abbrev Triple := Bool × Bool × Bool

def triple (x : Row) (t : Nat) : Triple := (run x t 5,run x (t+1) 5,run x (t+2) 5)

def stamp (z : Nat) : Triple :=
  let d := fun i => localRule (z.testBit i) (z.testBit (i+1)) (z.testBit (i+2))
  (z.testBit 4,d 3,localRule (d 2) (d 3) (d 4))

abbrev high (q : Triple) := q.1=true ∨ q.2.2=true
abbrev edge (q : Triple) := q.1=true ∧ q.2.1=false

private theorem four : ∀ b : Bool, ∀ j : Fin (layer true b 4).size,
    let q := stamp ((layer true b 4).get j.val)
    high q → edge q := by decide +kernel

private theorem five : ∀ b : Bool, ∀ j : Fin (layer true b 5).size,
    high (stamp ((layer true b 5).get j.val)) := by decide +kernel

private theorem six : ∀ b : Bool, ∀ j : Fin (layer true b 6).size,
    ¬edge (stamp ((layer true b 6).get j.val)) := by decide +kernel

private theorem actual {x : Row} {z : Nat} (h : low x%2^7=z) :
    triple x 0=stamp z := by
  have e (i : Nat) (l : i<7) : x (1+↑i)=z.testBit i := by
    rw [←h,←Agree.truncate _ _ _ l,low_bit _ (by omega)]
  have a : x 3=z.testBit 2 := e 2 (by decide)
  have b : x 4=z.testBit 3 := e 3 (by decide)
  have c : x 5=z.testBit 4 := e 4 (by decide)
  have d : x 6=z.testBit 5 := e 5 (by decide)
  have f : x 7=z.testBit 6 := e 6 (by decide)
  change (x 5,localRule (x 4) (x 5) (x 6),
    localRule (localRule (x 3) (x 4) (x 5)) (localRule (x 4) (x 5) (x 6))
      (localRule (x 5) (x 6) (x 7)))=_
  rw [a,b,c,d,f]
  rfl

variable {p : Stream} {x : Row} {k : Nat}

theorem incompatible (h : Installed p x) {i j k : Nat} (a : memory p i=true)
    (b : memory p j=true) (c : memory p k=true) :
    ¬(triple x (11*i+4)=triple x (11*j+5) ∧ triple x (11*j+5)=triple x (11*k+6)) := by
  have known (s : Nat) (m : memory p s=true) (d : Nat) (l : 4≤d) (u : d≤6) :
      ∃ z : Fin (layer true (p s) d).size,
        triple x (11*s+d)=stamp ((layer true (p s) d).get z.val) := by
    have v := layerAt h s d (by omega)
    rw [m] at v
    obtain ⟨z,e⟩ := v
    have w : (layer true (p s) d).width=7 := by
      rcases (show d=4 ∨ d=5 ∨ d=6 by omega) with rfl|rfl|rfl <;> cases p s <;> decide
    rw [w] at e
    have y := actual e
    refine ⟨z,?_⟩
    rw [←y,triple,triple,run_add x (11*s+d) 1,run_add x (11*s+d) 2]
    rfl
  obtain ⟨u,e⟩ := known i a 4 (by decide) (by decide)
  obtain ⟨v,f⟩ := known j b 5 (by decide) (by decide)
  obtain ⟨w,g⟩ := known k c 6 (by decide) (by decide)
  have r : high (triple x (11*i+4)) → edge (triple x (11*i+4)) := by rw [e];exact four _ u
  have s : high (triple x (11*j+5)) := by rw [f];exact five _ v
  have t : ¬edge (triple x (11*k+6)) := by rw [g];exact six _ w
  rintro ⟨l,q⟩
  rw [l] at r
  rw [←q] at t
  exact t (r s)

private def inverse : Nat → Nat
  | 1 => 1
  | 2 => 6
  | 3 => 4
  | 4 => 3
  | 5 => 9
  | 6 => 2
  | 7 => 8
  | 8 => 7
  | 9 => 5
  | _ => 10

private theorem shift {d : Nat} (a : d%11≠0) :
    ∃ m j,m≤10 ∧ d*m=11*j+1 := by
  have g : ∀ i : Fin 11,i.val≠0 →
      inverse i.val≤10 ∧ (i.val*inverse i.val)%11=1 := by unfold inverse;decide +kernel
  obtain ⟨l,e⟩ := g ⟨d%11,by omega⟩ a
  let m := inverse (d%11)
  change m≤10 at l
  change (d%11*m)%11=1 at e
  have q : (d*m)%11=1 := by rw [Nat.mul_mod,Nat.mod_eq_of_lt (by omega : m<11),e]
  exact ⟨m,d*m/11,l,by omega⟩

theorem short_gap (h : Installed p x) (hit : p k=true)
    {t d : Nat} (l : 11*k+8≤t) (a : d%11≠0) :
    ∃ i,i<20*d+13 ∧ run x (t+i) 5≠run x (t+i+d) 5 := by
  apply Classical.byContradiction
  intro y
  obtain ⟨m,j,u,e⟩ := shift a
  have v : d*m≤10*d := by rw [Nat.mul_comm];exact Nat.mul_le_mul_right _ u
  have r (i : Nat) (z : t≤i) (b : i≤t+10*d+12) (n : Nat) (f : n≤10) :
      run x i 5=run x (i+d*n) 5 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,ih (by omega)]
      have c : d*n≤10*d := by rw [Nat.mul_comm];exact Nat.mul_le_mul_right _ (by omega)
      apply Classical.byContradiction
      intro g
      apply y
      refine ⟨i+d*n-t,by omega,?_⟩
      rw [Nat.add_sub_of_le (by omega)]
      exact g
  have pair (i : Nat) (a : t≤i) (b : i≤t+10*d+10) :
      triple x i=triple x (i+d*m) := by
    rw [triple,triple,r i a (by omega) m u,r (i+1) (by omega) (by omega) m u,
      r (i+2) (by omega) (by omega) m u,
      show i+1+d*m=i+d*m+1 by omega,show i+2+d*m=i+d*m+2 by omega]
  let z := (t+6)/11
  have w : t≤11*z+4 ∧ 11*z+4≤t+10 := by unfold z;omega
  have f (i : Nat) (a : z≤i) : memory p i=true :=
    (stored _ _).mpr ⟨k,by omega,hit⟩
  apply incompatible h (f z (by omega)) (f (z+j) (by omega)) (f (z+2*j) (by omega))
  exact ⟨by rw [pair (11*z+4) (by omega) (by omega),show 11*z+4+d*m=11*(z+j)+5 by omega],
    by rw [pair (11*(z+j)+5) (by omega) (by omega),show 11*(z+j)+5+d*m=11*(z+2*j)+6 by omega]⟩

theorem lower (h : Installed p x) (sp : Spaced p) (hit : p k=true)
    {d : Nat} (a : 0<d) (q : ∃ n,∀ t,n≤t → run x t 5=run x (t+d) 5) :
    22≤d ∧ d%11=0 := by
  obtain ⟨n,g⟩ := q
  let t := n+11*k+8
  have l : n≤t ∧ 11*k+8≤t := by unfold t;omega
  have f : d%11=0 := by
    apply Classical.byContradiction
    intro b
    obtain ⟨i,_,v⟩ := short_gap h hit l.2 b
    exact v (g _ (by omega))
  have u : d≠11 := by
    rintro rfl
    obtain ⟨i,_,v⟩ := irreversible h sp hit l.2
    exact v (g _ (by omega))
  exact ⟨by omega,f⟩

end Rule30.Quick.Stop.Fifth
