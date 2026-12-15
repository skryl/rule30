import Rule30.DoubleTapeStride
import Rule30.PulseCycle

/-!
Rigidity of a single restored marker. A common lower controller
which restores the stock even for one sufficiently large input
and output is forced to agree everywhere with the stock.
Consequently the exact travel law determines all remaining edits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Stride
open Ruler Routing.Op Two.Feedback.Five
set_option Elab.async false

def Sync (t w : Nat) := (11*(t:Int)-w)%101=0

def Packed (x : Row) (c : Nat) := LeftEq x (stock 0) ∧ Data x c

variable {t w c d k : Nat} {x y : Row}

theorem Packed.lane (h : Packed x c) : Lane .right x 0 (base c) :=
  h.2.lane h.1

theorem Sync.phase (h : Sync t w) (i : Int) : stock t i=stock 0 (i+w) := by
  unfold stock
  apply bit.same
  unfold Sync at h
  omega

theorem Packed.before (h : Packed (Guarded.after x t w) d) (i : Int)
    (hi : i+w<base d) : frame x t i=stock 0 (i+w) := by
  have a := h.lane.early _ hi
  rwa [Guarded.after,shift,show i+↑w+ -↑w=i by omega] at a

private theorem signature (j : Fin 101) :
    (∀ i : Fin 6, bit (j.val+i.val)=bit i.val) → j.val=0 := by
  decide +revert +kernel

theorem Packed.align (a : Data x c) (b : Packed (Guarded.after x t w) d)
    (big : 100+2*t<base c) (high : 100+w<base d) : Sync t w := by
  let j : Fin 101 := ⟨((11*(t:Int)-w)%101).toNat,by omega⟩
  have J : (j.val:Int)=(11*(t:Int)-w)%101 := by dsimp [j];omega
  suffices j.val=0 by unfold Sync;omega
  apply signature
  intro z
  let i := ((z.val:Int)-95-w)%101
  have lo : 0≤i := by unfold i;omega
  have hi : i≤100 := by unfold i;omega
  have eq : frame x t i=frame (stock 0) t i := by
    apply light_cone
    exact fun u _ _ => a.1 _ (by omega) (by omega)
  rw [b.before _ (by omega),phase,Nat.zero_add] at eq
  unfold stock at eq
  exact (bit.same (j:=95+i+11*t) (by unfold i;omega)).trans
    (eq.symm.trans (bit.same (by unfold i;omega)))

theorem Packed.restore (a : Data x c) (b : Packed (Guarded.after x t w) d)
    (big : 100+2*t<base c) (high : 100+w<base d) : LeftEq x (stock 0) := by
  have sync := Packed.align a b big high
  have restore (n : Nat) : ∀ i : Int, -↑n≤i → i<0 → x i=stock 0 i := by
    induction n with
    | zero => intro i _ _;omega
    | succ n ih =>
      intro i lo hi
      apply Pulse.finite_unique (n:=t)
      · intro u l r
        by_cases small : u<0
        · exact ih u (by omega) small
        exact a.1 u (by omega) (by omega)
      rw [b.before _ (by omega),phase,Nat.zero_add,sync.phase]
  exact fun i hi => restore (-i).toNat i (by omega) hi

theorem Packed.first (b : Packed (Guarded.after x t w) d) (p : Sync t w) :
    First (frame x t) t (mark d-w) := by
  have f := lane.first b.lane
  unfold mark
  constructor
  · intro j hi
    have e := f.1 (j+w) (by omega)
    rw [p.phase]
    rwa [Guarded.after,shift,show j+↑w+ -↑w=j by omega] at e
  rw [p.phase,show base d+3-↑w+↑w=base d+3 by omega]
  exact fun eq => f.2 (by rw [Guarded.after,shift,← Int.sub_eq_add_neg,eq])

theorem Packed.travel (a : Packed x c) (k : Nat) :
    First (frame x (10*k)) (10*k) (mark c-9*k) := by
  have e := lane.first (a.lane.right k).1
  rwa [Nat.zero_add,show base c-9*↑k+3=mark c-9*k by unfold mark;omega] at e

theorem Packed.rigid (a : Packed x c) (b : Packed (Guarded.after x t w) d)
    (p : Sync t w) : t=10*(t/10) ∧ w+101*c=9*(t/10)+101*d := by
  have mid := b.first p
  have lo : mark c-9*(t/10:Nat)≤mark d-w+2*(t%10:Nat) := by
    apply (a.travel (t/10)).bound
    rwa [← add,show 10*(t/10)+t%10=t by omega]
  have hi : mark d-w≤mark c-9*(↑(t/10:Nat)+1)+2*↑(10-t%10:Nat) := by
    rw [show (↑(t/10:Nat)+1:Int)=↑(t/10+1:Nat) by omega]
    apply mid.bound
    rw [← add,show t+(10-t%10)=10*(t/10+1) by omega]
    exact a.travel _
  unfold mark base at lo hi
  unfold Sync at p
  let z := (11*(t:Int)-w)/101-↑(t/10:Nat)-c+d
  have bound : 0≤101*z ∧ 101*z≤92 := by unfold z;omega
  have zero : z=0 := by omega
  unfold z at zero
  omega

/-- The lower program is common, but the high continuations can be
different for every input, even chosen with knowledge of the answer. -/
def Acts (m t w : Nat) (y : Row) (f : Nat → Nat) :=
  ∀ c, m≤c → ∃ x : Row, LeftEq x y ∧ Data x c ∧ Packed (Guarded.after x t w) (f c)

variable {m : Nat} {f : Nat → Nat}

theorem Acts.force (h : Acts m t w y f) (c : Nat) (ge : m≤c)
    (big : 100+2*t<base c) (high : 100+w<base (f c)) :
    LeftEq y (stock 0) ∧ Sync t w := by
  obtain ⟨x,lo,a,b⟩ := h c ge
  exact ⟨fun i p => (lo _ p).symm.trans (Packed.restore a b big high _ p),
    Packed.align a b big high⟩

private theorem cofinal (h : ∀ n, ∃ c, n≤f c) (m n : Nat) : ∃ c, m≤c ∧ n≤f c := by
  induction m generalizing n with
  | zero =>
    obtain ⟨c,ge⟩ := h n
    exact ⟨_,Nat.zero_le _,ge⟩
  | succ m ih =>
    obtain ⟨c,lo,ge⟩ := ih (n+f m+1)
    have ne : c≠m := by intro eq;subst c;omega
    exact ⟨c,by omega,by omega⟩

theorem Acts.rigid (h : Acts m t w y f) (unbounded : ∀ n, ∃ c, n≤f c) :
    LeftEq y (stock 0) ∧ t=10*(t/10) ∧ w+101*m=9*(t/10)+101*(f m) ∧
    ∀ c, m≤c → f c+m=c+f m := by
  obtain ⟨c,ge,hi⟩ := cofinal unbounded (m+2*t+1) (w+1)
  obtain ⟨low,p⟩ := h.force c (by omega) (by unfold base;omega) (by unfold base;omega)
  have result (d : Nat) (le : m≤d) : t=10*(t/10) ∧ w+101*d=9*(t/10)+101*(f d) := by
    obtain ⟨x,v,a,b⟩ := h d le
    exact Packed.rigid ⟨fun i l => (v i l).trans (low _ l),a⟩ b p
  obtain ⟨eq,width⟩ := result m (Nat.le_refl _)
  refine ⟨low,eq,width,?_⟩
  intro d le
  have := (result d le).2
  omega

theorem Acts.total (h : Acts 0 t w y f) (unbounded : ∀ n, ∃ c, n≤f c) :
    ∀ c, f c=c+f 0 := by
  intro c
  have := (h.rigid unbounded).2.2.2 c (Nat.zero_le _)
  omega

theorem no_debit (t w : Nat) (y : Row) : ¬Acts 0 t w y (fun c => c-1) := by
  intro h
  have := h.total (fun n => ⟨n+1,by omega⟩) 1
  contradiction

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Stride
