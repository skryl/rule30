import Rule30.ForwardLoomForgeDriveSweep

/-! No source commands are omitted between the stations on live
ordinary runs. Each is the first or second digit of a physical entry. -/
namespace Rule30.ForwardLoom.Forge.Drive

variable {w : Word} {j d : Nat}

theorem boundary (w : Word) (j : Nat) :
    depth w j 0=lap w j ∧ depth w j w.length=lap w (j+1) := by
  constructor
  · rfl
  simp [depth,lap,Nat.add_mul,Nat.add_assoc]

theorem positive (g : true∈w) : 0<(pile false w).length := by
  induction w with
  | nil => contradiction
  | cons b v ih =>
    rw [pile_cons,List.length_append]
    cases b
    · have u := ih (by simpa using g)
      omega
    simp [issue];omega

theorem locate (l : lap w j≤d) (h : d<lap w (j+1)) :
    ∃i,w[i]?=some true ∧ (d=depth w j i ∨ d=depth w j i+1) := by
  suffices r : ∀m≤w.length,d<depth w j m →
      ∃i,w[i]?=some true ∧ (d=depth w j i ∨ d=depth w j i+1) by
    exact r w.length (by omega) (by rw [(boundary w j).2];exact h)
  intro m b u
  induction m with
  | zero => rw [(boundary w j).1] at u;omega
  | succ m ih =>
    by_cases a : d<depth w j m
    · exact ih (by omega) a
    have g : m<w.length := b
    rw [depth_succ g] at u
    cases e : w[m] <;> rw [e] at u
    · simp at u;omega
    simp at u
    exact ⟨m,(List.getElem?_eq_getElem g).trans (by rw [e]),by omega⟩

theorem cover (g : true∈w) (h : w.length≤d) :
    ∃j i : Nat,w[i]?=some true ∧ (d=depth w j i ∨ d=depth w j i+1) := by
  let u := (pile false w).length
  let m := d-w.length
  have l : 0<u := positive g
  have a : m%u+m/u*u=m := by rw [Nat.mul_comm (m/u) u,Nat.mod_add_div]
  have b := Nat.mod_lt m l
  let j := m/u
  change m%u+j*u=m at a
  refine ⟨j,locate ?_ ?_⟩
  · change w.length+j*u≤d
    unfold m at *
    omega
  change d<w.length+(j+1)*u
  rw [Nat.add_mul,Nat.one_mul]
  unfold m at *
  omega

theorem live_coverage (q : Unmarked w) (f : w.length%2=0) (g : true∈w)
    (h : w.length≤d) :
    ∃j i : Nat,
      let x := readAt w j i
      let z := writeAt w j i
      let p : Int := station w.length j
      inlet x p=[false,true] ∧ valid.fires (atPort z p) ∧
        (d=depth w j i ∧ emitted (epoch w d)=[] ∨
         d=depth w j i+1 ∧ emitted (epoch w d)=fresh z p) := by
  obtain ⟨j,i,v,h⟩ := cover g h
  have u : Admitted w j := .inr f
  obtain ⟨a,b,c,_,e,_⟩ := active_command q u v
  have r := pairCommands q u v
  rw [r.1] at a
  refine ⟨j,i,a,e.mpr ?_,?_⟩
  · rw [marked,r.2.2.2.1]
    simp [odd,f]
  rcases h with rfl|rfl
  · exact .inl ⟨rfl,b⟩
  exact .inr ⟨rfl,c.symm⟩

end Rule30.ForwardLoom.Forge.Drive
