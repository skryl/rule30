import Rule30.ForwardRestore
import Rule30.ForwardSignal

/-!
All old computations repeat at each allocation. On the alternative
ordinary orbit a single observed XOR is zero. Every earlier window
keeps its complete history. The changed ray continues alternating with
the opposite phase and every newly attached pair is zero.
-/
namespace Rule30.Twin.Dual.Bank
open RingScan

variable (D : Nat) (v : Nat → Pair) (f : Nat → Update)

theorem operate {i n : Nat} (h : i≤D+n) :
    let x := seed D v f
    let j := start D i
    let u := valueAt D v f i
    let y := frame D x n 2
    ports (frame D x n 0) j=u ∧
    y (j+32)=(u.a ^^ u.b) ∧ y (j+34)=u.a ∧
    ports (frame D x n 6) (j+70)=opcode D f i u := by
  have q := executed D (active D v f h) n (fits D (by omega))
  have e (r : Nat) : atTime (frame D (seed D v f) n 0) (stamp D n r-stamp D n 0)=
      frame D (seed D v f) n r := by
    have a : stamp D n 0≤stamp D n r := chronology D (Nat.le_refl _) (by unfold count;omega)
    rw [frame,following,Nat.add_sub_of_le a]
    rfl
  dsimp only at q
  rw [e,e] at q
  exact q

theorem allocate {i n : Nat} (h : i≤n) :
    let x := seed D v f
    let j := base D i
    let next := base D (i+1)
    ports (frame D x (n+1) 0) next=ports (frame D x n 6) (j+70) ∧
    (∀ k<110,frame D x (n+1) 0 (j+k)=frame D x n 0 (j+k)) := by
  have a := (active D v f (show D+(i+1)≤D+(n+1) by omega)).read
  have b := (operate D v f (show D+i≤D+n by omega)).2.2.2
  dsimp only at b ⊢
  rw [edge D (i+1),← Nat.add_assoc,produced] at a
  rw [edge D i] at b
  refine ⟨a.trans b.symm,?_⟩
  intro k u
  have e : base D i+110≤span D n := wider D h
  exact retained D _ (Nat.le_succ n) _ _ (by omega)

theorem fresh {i n : Nat} (h : i≤n) (a : opcode D f (D+i)=rotate) :
    let x := seed D v f
    let j := base D i
    let y := frame D x n 2
    let p := ports (frame D x n 0) j
    y (j+32)=(p.a ^^ p.b) ∧ y (j+34)=p.a ∧
    ports (frame D x n 6) (j+70)=⟨y (j+32),y (j+34)⟩ ∧
    ports (frame D x (n+1) 0) (base D (i+1))=⟨y (j+32),y (j+34)⟩ := by
  have b := operate D v f (show D+i≤D+n by omega)
  dsimp only at b ⊢
  rw [edge D i,a] at b
  obtain ⟨e,q,t,u⟩ := b
  have g := (allocate D v f h).1
  rw [g,e,u,q,t]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem earlier {n : Nat} {i : Nat} (a : i<D+n) (t j : Nat) (b : j<110) :
    atTime (alternative D v f n) t (start D i+j)=
    atTime (seed D v f) t (start D i+j) := by
  have h := separate D a
  rw [edge] at h
  exact persistent _ _ _ _ _ _ (by omega)

theorem repeated {n m : Nat} (h : live D v f n) (b : n≤m) :
    let j := base D n
    let x := seed D v f
    let y := alternative D v f n
    ports (frame D x m 0) j=low ∧ frame D x m 2 (j+32)=true ∧
    ports (frame D y m 0) j=both ∧ frame D y m 2 (j+32)=false := by
  let j := base D n
  let x := seed D v f
  let y := alternative D v f n
  have e (z : Tape) (r k : Nat) (u : k<j+110) :
      frame D z m r k=frame D z n r k := retained D z b r k u
  have w := active D v f (Nat.le_refl (D+n))
  rw [edge,h.1] at w
  have t := (signal D v f h).2
  dsimp only at t ⊢
  have lo : frame D y n 0 (j+12)=true := by
    rw [frame,persistent D v f n _ _ (by unfold j;omega)]
    exact congrArg Pair.a w.read
  have c (u : Nat) (a : u<j+32) :
      frame D y n 2 u=passes (frame D x n 0) 2 u := by
    rw [← second D x n u (by change u<j+110;omega),frame,frame]
    exact persistent D v f n _ _ a
  have d := w.readback (y:=frame D y n 2) (fun u a _ => c u a)
  have hi : frame D y n 0 (j+32)=true := by
    have q : frame D y n 2 (j+32)=false := t.2
    have z := d.2
    rw [← show j=base D n from rfl,q] at z
    have r : steps (frame D y n 2) 2 (j+32)=frame D y n 0 (j+32) := by
      have a : steps (frame D y n 2) 2 (j+32)=
          steps (passes (frame D y n 0) 2) 2 (j+32) :=
        local_steps _ _ (fun k l _ => second D _ _ _ (by change k<j+110;omega))
      rw [a,cancel]
    rw [← r,z];rfl
  rw [read_ports (show base D n+40≤j+110 by unfold j;omega) (e x 0),
    read_ports (show base D n+40≤j+110 by unfold j;omega) (e y 0),
    e x 2 _ (by unfold j;omega),e y 2 _ (by unfold j;omega)]
  refine ⟨w.read,t.1,?_,t.2⟩
  change ports (frame D y n 0) j=_
  rw [ports,lo,hi]
  rfl

theorem after_clear {n i m : Nat} (h : live D v f n) (b : n<i) (a : i≤m) :
    Window (frame D (alternative D v f n) m 0) (base D i) zero rotate := by
  have x := gap D n
  have z := ordered D (show n+1≤i by omega)
  have q := stopped D v f h (slot D i) (by omega)
  rw [shifted,show plan (f D) (slot D i)=rotate from if_neg (by omega)] at q
  apply (window_of_entry q).copy
  intro k u
  have w : 110*D+address (slot D i)+k<span D i := by unfold span cover;omega
  rw [retained D _ a _ _ w,timed D _ _ _ _ (Nat.lt_of_lt_of_le w (wider D (by omega)))]
  rfl

end Rule30.Twin.Dual.Bank
