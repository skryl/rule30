import Rule30.BobbinLogicTailPrimeEpochResumeGate

/-!
An arbitrary finite controller returning after k Q pulses carries
an unbounded register on its western side. At the first cell where
a shift by p controller periods makes a difference, it always does,
even between instruction boundaries. Each such cell doubles the
number of distinct time classes of the full prefix. No actual period
search is required in the definition of the physical row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Layers
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (strip)
open Ruler (frame)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

variable {s x y : Tape} {d m n r k i j p : Nat}

def view (s : Tape) (t : Nat) := Three.western (frame (Quad.Pulse.Beat.Toggle.board s) t)
def record (s : Tape) (r t : Nat) := drop (view s t) r
def current (s : Tape) (r k i : Nat) := record s r (12*k*i)
def Rest (s : Tape) (r k : Nat) := Same r (view s (12*k)) s

theorem start (s : Tape) : view s 0=s := by
  rw [view,Ruler.origin,(Quad.Pulse.Beat.Toggle.installed _).2]

theorem origin (s : Tape) (r k : Nat) : current s r k 0=drop s r := by
  rw [current,Nat.mul_zero,record,start]

theorem clock (s : Tape) (k : Nat) : view s (12*k)=fillTrace (stack k) s := by
  obtain ⟨e,f⟩ := Quad.Pulse.Beat.Toggle.installed s
  rw [view,Quad.Pulse.Beat.Toggle.clock e,f]

theorem advance (s : Tape) (k i t : Nat) :
    view s (12*k*i+t)=fillTrace (strip t) (view s (12*k*i)) := by
  rw [Nat.mul_assoc,view,Ruler.add,Quad.Pulse.Beat.Toggle.action
    (Quad.Pulse.Beat.Toggle.periodic (Quad.Pulse.Beat.Toggle.installed s).1 (k*i))]
  rfl

theorem Rest.returns (h : Rest s r k) (i : Nat) :
    Same r (view s (12*k*i)) s := by
  induction i with
  | zero => rw [Nat.mul_zero,start];exact fun _ _ => rfl
  | succ i ih =>
    rw [Nat.mul_succ,advance,Quad.Pulse.Beat.Toggle.multiple]
    have z : Same r (fillTrace (stack k) s) s := by rw [←clock];exact h
    exact (Same.trans (fillLocalMany ih _) z)

theorem cut (h : Same r x y) : Same n (drop x r) (drop y r) ↔ Same (r+n) x y := by
  constructor
  · intro z j l
    by_cases a : j<r
    · exact h j a
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
    exact z i (by omega)
  intro u j l
  exact u (r+j) (by omega)

theorem during (h : Rest s r k) (i j t : Nat) :
    Same n (record s r (12*k*i+t)) (record s r (12*k*j+t)) ↔
      Same n (current s r k i) (current s r k j) := by
  have l := (h.returns i).trans (h.returns j).symm
  rw [record,record,current,current,record,record,advance,advance,
    cut (fillLocalMany l (strip t)),Resume.sameFill,←cut l]

theorem edge (h : Edge (drop s r) d) (k i : Nat) :
    Edge (current s r k i) (d+24*k*i) := by
  have e : Edge s (r+d) := by
    refine ⟨h.1,?_⟩
    intro j l
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : r≤j)
    exact h.2 a (by omega)
  have z := e.walk (stack (k*i))
  rw [←clock,stack,Twin.train_len,List.length_nil,Nat.add_zero,
    show Ripple.history.length=12 by rfl,show r+d+2*(12*(k*i))=r+(d+24*k*i) by
    rw [←Nat.mul_assoc 2 12,←Nat.mul_assoc 24 k];omega] at z
  rw [current,record,Nat.mul_assoc]
  exact ⟨z.1,fun a l => z.2 (r+a) (by omega)⟩

theorem first (h : s d≠x d) : ∃n≤d, Same n s x ∧ s n≠x n := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases e : Same d s x
    · exact ⟨d,by omega,e,h⟩
    have g : ∃j<d, s j≠x j := by
      apply Classical.byContradiction
      intro f
      exact e fun j l => Classical.byContradiction fun v => f ⟨j,l,v⟩
    obtain ⟨j,l,a⟩ := g
    obtain ⟨n,m,v⟩ := ih j l a
    exact ⟨n,by omega,v⟩


variable {u : Nat}

def Exact (s : Tape) (r u m p : Nat) :=
  ∀i j, Same m (current s r u i) (current s r u j) ↔ i%p=j%p

def HalfPeriod (s : Tape) (r u n p : Nat) :=
  ∀t, let a := record s r t
      let z := record s r (12*u*p+t)
      Same n a z ∧ a n≠z n

theorem leading (a : Rest s r u) (h : Same n (current s r u 0) (current s r u p))
    (f : current s r u 0 n≠current s r u p n) : HalfPeriod s r u n p := by
  intro t
  dsimp only
  have g := (during a 0 p t).mpr h
  rw [Nat.mul_zero,Nat.zero_add] at g
  refine ⟨g,?_⟩
  intro l
  have z : Same (n+1) (record s r (12*u*0+t)) (record s r (12*u*p+t)) := by
    rw [Nat.mul_zero,Nat.zero_add]
    intro j hj
    by_cases e : j=n
    · rwa [e]
    exact g j (by omega)
  exact f ((during a 0 p t).mp z n (by omega))

theorem HalfPeriod.doubled (h : HalfPeriod s r u n p) :
    Same (n+1) (current s r u (p+p)) (current s r u 0) := by
  have z := h 0
  have v := h (12*u*p)
  dsimp only at z v
  rw [Nat.add_zero] at z
  rw [←Nat.mul_add] at v
  change Same n (current s r u 0) (current s r u p) ∧
    current s r u 0 n≠current s r u p n at z
  change Same n (current s r u p) (current s r u (p+p)) ∧
    current s r u p n≠current s r u (p+p) n at v
  intro j hj
  by_cases l : j<n
  · exact ((z.1.trans v.1) j l).symm
  rw [show j=n by omega]
  have a : ∀x y z : Bool, x≠y → y≠z → z=x := by decide
  exact a _ _ _ z.2 v.2

theorem reduce (a : Rest s r u) (hp : 0<p)
    (h : Same m (current s r u p) (current s r u 0)) (i : Nat) :
    Same m (current s r u i) (current s r u (i%p)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i<p
    · rw [Nat.mod_eq_of_lt l]
      exact fun _ _ => rfl
    have z := (during a p 0 (12*u*(i-p))).mpr h
    rw [←Nat.mul_add,Nat.add_sub_of_le (by omega : p≤i),Nat.mul_zero,Nat.zero_add] at z
    rw [Nat.mod_eq_sub_mod (by omega : p≤i)]
    exact z.trans (ih _ (by omega))

private theorem casesTwo (u : i<p+p) (v : j<p+p) (h : i%p=j%p) :
    i=j ∨ i=j+p ∨ j=i+p := by
  by_cases a : i<p
  · rw [Nat.mod_eq_of_lt a] at h
    by_cases d : j<p
    · rw [Nat.mod_eq_of_lt d] at h;omega
    rw [Nat.mod_eq_sub_mod (by omega : p≤j),Nat.mod_eq_of_lt (by omega : j-p<p)] at h
    omega
  rw [Nat.mod_eq_sub_mod (by omega : p≤i),Nat.mod_eq_of_lt (by omega : i-p<p)] at h
  by_cases d : j<p
  · rw [Nat.mod_eq_of_lt d] at h;omega
  rw [Nat.mod_eq_sub_mod (by omega : p≤j),Nat.mod_eq_of_lt (by omega : j-p<p)] at h
  omega

theorem extend (a : Rest s r u) (hp : 0<p) (g : Exact s r u m p) (h : HalfPeriod s r u n p) (l : m≤n) :
    Exact s r u (n+1) (p+p) := by
  have diff (i : Nat) : current s r u i n≠current s r u (i+p) n := by
    have z := h (12*u*i)
    dsimp only at z
    rw [←Nat.mul_add,Nat.add_comm p i] at z
    exact z.2
  intro i j
  have w := reduce a (by omega) h.doubled i
  have f := reduce a (by omega) h.doubled j
  constructor
  · intro r
    have v := w.symm.trans (r.trans f)
    have e := (g (i%(p+p)) (j%(p+p))).mp (fun t z => v t (by omega))
    rcases casesTwo (Nat.mod_lt _ (by omega : 0<p+p)) (Nat.mod_lt _ (by omega : 0<p+p)) e
      with z|z|z
    · exact z
    · rw [z] at v
      exact False.elim (diff _ (v n (by omega)).symm)
    rw [z] at v
    exact False.elim (diff _ (v n (by omega)))
  intro z
  rw [z] at w
  exact w.trans f.symm


theorem higher (a : Rest s r u) (hu : 0<u) (hp : 0<p) (e : Edge (drop s r) d)
    (g : Exact s r u m p) :
    ∃n≤d+24*u*p, m≤n ∧ HalfPeriod s r u n p ∧ Exact s r u (n+1) (2*p) := by
  have v : 0<24*u*p := Nat.mul_pos (Nat.mul_pos (by decide) hu) hp
  have z : current s r u 0 (d+24*u*p)≠current s r u p (d+24*u*p) := by
    rw [origin,e.2 _ (by omega),(edge e u p).1]
    decide
  obtain ⟨n,l,h,f⟩ := first z
  have t := (g 0 p).mpr (by simp)
  have w : m≤n := by
    by_cases c : m≤n
    · exact c
    exact False.elim (f (t n (by omega)))
  rw [Nat.two_mul]
  exact ⟨n,l,w,leading a h f,extend a hp g (leading a h f) w⟩

theorem dial (a : Rest s r u) (hu : 0<u) (e : Edge (drop s r) d) (k : Nat) :
    ∃n≤d+24*u*2^k, HalfPeriod s r u n (2^k) ∧ Exact s r u (n+1) (2^(k+1)) := by
  induction k with
  | zero =>
    have g : Exact s r u 0 1 := by
      intro i j
      constructor
      · intro _;omega
      intro _ _ h;omega
    obtain ⟨n,l,_,h,f⟩ := higher a hu (by decide) e g
    exact ⟨n,l,h,f⟩
  | succ k ih =>
    obtain ⟨m,_,_,g⟩ := ih
    obtain ⟨n,l,_,h,f⟩ := higher a hu (Nat.pow_pos (by decide)) e g
    rw [Nat.pow_succ 2 (k+1),Nat.mul_comm (2^(k+1)) 2]
    exact ⟨n,l,h,f⟩

theorem levels (a : Rest s r u) (hu : 0<u) (e : Edge (drop s r) d) (k : Nat) :
    ∃n≤d+24*u*2^k, HalfPeriod s r u n (2^k) ∧
      ∀t i j, Same (n+1) (record s r (12*u*i+t))
          (record s r (12*u*j+t)) ↔ i%2^(k+1)=j%2^(k+1) := by
  obtain ⟨n,l,h,g⟩ := dial a hu e k
  exact ⟨n,l,h,fun _ _ _ => (during a _ _ _).trans (g _ _)⟩

end Field.Pair.Prime.Epoch.Half.Memory.Layers
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
