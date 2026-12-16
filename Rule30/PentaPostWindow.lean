import Rule30.PentaPostPort

/-! A western raw block can prescribe a horizontal interval at
its maximum-speed front. The prescribed interval can be the base
of a complete local spacetime observation. -/
namespace Rule30.Penta.Post.Entrance
set_option Elab.async false
variable {rows : Signal → Row} {i : Int} {D n k d H : Nat}

def base (rows : Signal → Row) (i : Int) (D H : Nat) (u : Signal) : Signal :=
  fun d => run (rows u) (D+H) (i+↑H-↑d)

def sign (rows : Signal → Row) (i : Int) (D H : Nat) (u : Signal) : Signal :=
  fun d => base rows i D H (clip u d) d

theorem sign_prior (rows : Signal → Row) (i : Int) (D H : Nat) :
    Prior (sign rows i D H) := by
  intro u v j g
  rw [sign,sign,clipped g]

theorem projects (h : Open rows i D n) (u v : Signal) (s : d<n)
    (e : ∀j<d,u j=v j) (H : Nat) :
    base rows i D H u d=base rows i D H v d ↔ u d=v d := by
  have g (z : Int) (l : i-↑(D+d)<z) : rows u z=rows v z := by
    by_cases a : i-↑D<z
    · exact h.east u v z a
    let j := (i-z).toNat-D
    have r : j<d := by unfold j;omega
    rw [show z=i-↑(D+j) by unfold j;omega]
    exact (h.cell u v j (Nat.lt_trans r s) (fun b k => e b (by omega))).mpr (e j r)
  constructor
  · intro y
    apply Classical.byContradiction
    intro ne
    have f : Rightmost (rows u) (rows v) (i-↑(D+d)) :=
      ⟨fun a => ne ((h.cell u v d s e).mp a),g⟩
    have a := (f.after (D+H)).1
    rw [show i-↑(D+d)+↑(D+H)=i+H-d by omega] at a
    exact a y
  intro y
  apply Buffer.cone
  intro z l _
  by_cases a : i-↑(D+d)<z
  · exact g z a
  rw [show z=i-↑(D+d) by omega]
  exact (h.cell u v d s e).mpr y

theorem placed (h : Open rows i D n) (u : Signal) (s : d<n) (H : Nat) :
    base rows i D H u d=(u d ^^ sign rows i D H u d) := by
  have a := projects h u (clip u d) s (fun _ l => (prior u l).symm) H
  rw [show clip u d d=false by simp [clip]] at a
  exact (by decide : ∀x y z : Bool,(x=y ↔ z=false) → x=(z ^^ y)) _ _ _ a

theorem window (h : Open rows i D n) (r : Signal) (k H : Nat) (l : k≤n) :
    ∃u : Signal, (∀d<k,base rows i D H u d=r d) ∧ (∀d≥k,u d=true) := by
  let v := wire (sign rows i D H) r
  let u : Signal := fun j => if j<k then v j else true
  refine ⟨u,?_,fun j e => if_neg (by omega)⟩
  intro j e
  rw [(projects h u v (by omega : j<n) (fun _ r' => if_pos (by omega)) H).mpr (if_pos e),
    placed h v (by omega),prescribed (sign_prior ..)]

theorem copy (h : Open rows i D n) (y : Row) (j : Int) (k H : Nat)
    (l : k+2*H+1<n) :
    ∃u, (¬Halts CTS.next CTS.halted (CTS.initial Literal.repeatOne (word n u))) ∧
      ∀t≤H,∀z : Int,-↑k≤z → z≤0 →
        run (rows u) (D+H+t) (i+z)=run y t (j+z) := by
  let r : Signal := fun d => y (j+↑H-↑d)
  obtain ⟨u,a,b⟩ := window h r _ H (Nat.le_of_lt l)
  refine ⟨u,Literal.never (high l (b _ (Nat.le_refl _))),?_⟩
  intro t e z m w
  let y' : Row := fun r => y (r+(j-i))
  have g : run y' t (i+z)=run y t (j+z) := by
    unfold y'
    rw [TrackOrigin.shifted]
    change run y t (i+z+(j-i))=_
    rw [show i+z+(j-i)=j+z by omega]
  rw [←g,run_add]
  apply Buffer.cone
  intro q v p
  let d := (i+↑H-q).toNat
  have r' := a d (by unfold d;omega)
  unfold r at r'
  rw [base,show i+↑H-↑d=q by unfold d;omega,
    show j+↑H-↑d=q+(j-i) by unfold d;omega] at r'
  exact r'

end Rule30.Penta.Post.Entrance
