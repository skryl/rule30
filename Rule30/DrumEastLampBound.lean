import Rule30.DrumEastLamp

/-! A limit on chaining copies of an entire register. An output cell
which is farther east than the changed record may not depend on it in a
literal shift. In the moving frame a rightmost difference nevertheless
advances 19 sites per command, until it leaves the observed window. -/
namespace Rule30.DrumEast.Lamp.Bound
open Recurrent (frame)
open Rotor.Front.Pulse (extract extract_bound)
set_option Elab.async false

/-- Inside the restored region a raw cell in the new frame depends only
on old cells at most r sites farther west, and arbitrary cells east.
The condition need hold only for the two specified rows. -/
def Local (p n r : Nat) (x y : Row) :=
  ∀i : Int,0≤i → i<n → (∀j,i-r≤j → x j=y j) → frame x p i=frame y p i

theorem front {x y : Row} {j : Int} (h : Rightmost x y j) (p : Nat) :
    frame x p (j+19*p)≠frame y p (j+19*p) := by
  rw [frame,frame,show j+19*p-6*(p:Int)=j+↑(13*p:Nat) by omega]
  exact (h.after (13*p)).1

/-- A literal hold or a shift to the west satisfies this restriction. -/
theorem shift {p n : Nat} {x y : Row} (s : Nat)
    (a : ∀i : Int,0≤i → i<n → frame x p i=x (i+s))
    (b : ∀i : Int,0≤i → i<n → frame y p i=y (i+s)) : Local p n 0 x y := by
  intro i lo hi h
  rw [a i lo hi,b i lo hi]
  exact h _ (by omega)

/-- With a common exterior, the last 19p stored cells already determine
every earlier one. The two western command tapes may even be different. -/
theorem recover {p n r : Nat} {x y : Row} (small : r<19*p)
    (h : Local p n r x y) (tail : ∀j : Int,n-19*(p:Int)≤j → x j=y j) :
    ∀i : Int,0≤i → x i=y i := by
  intro i lo
  apply Classical.byContradiction
  intro diff
  obtain ⟨j,d⟩ := exists_rightmost (fun e : x=y => diff (congrFun e i))
    (r:=(n:Int)-19*p) (fun k u => tail k (by omega))
  have a : i≤j := by
    apply Classical.byContradiction
    intro u
    exact diff (d.2 _ (by omega))
  have b : j<(n:Int)-19*p := by
    apply Classical.byContradiction
    intro u
    exact d.1 (tail j (by omega))
  exact front d p (h _ (by omega) (by omega) (fun k l => d.2 k (by omega)))

private theorem agree {x y : Row} {v : Int} {n : Nat}
    (h : extract x v n=extract y v n) : ∀k : Int,v≤k → k<v+n → x k=y k := by
  induction n generalizing v with
  | zero => intro k l u;omega
  | succ n ih =>
    intro k l u
    rw [extract,extract] at h
    by_cases e : k=v
    · subst k
      cases a : x v <;> cases b : y v <;> simp [a,b] at h ⊢ <;> omega
    have := Bool.toNat_le (x v)
    have := Bool.toNat_le (y v)
    exact ih (v:=v+1) (by omega) k (by omega) (by omega)

/-- This bound is independent of the length of the register. It allows
nonlinear state encodings and arbitrary auxiliary information in the west. -/
theorem capacity (p n r m : Nat) (small : r<19*p) (x : Nat → Row)
    (exterior : ∀i j,i<j → j<m → ∀k : Int,n≤k → x i k=x j k)
    (step : ∀i j,i<j → j<m → Local p n r (x i) (x j))
    (different : ∀i j,i<j → j<m → ∃k : Int,0≤k ∧ x i k≠x j k) :
    m≤2^(19*p) := by
  apply Classical.byContradiction
  intro big
  let a := (n:Int)-19*p
  obtain ⟨i,j,lt,le,e⟩ := Cascade.duplicate (2^(19*p))
    (fun i => extract (x i) a (19*p)) (fun i => extract_bound _ _ _)
  have jm : j<m := by omega
  have tail : ∀k : Int,a≤k → x i k=x j k := by
    intro k l
    by_cases w : k<n
    · exact agree (x:=x i) (y:=x j) (n:=19*p) e k l (by unfold a;omega)
    exact exterior i j lt jm k (by omega)
  obtain ⟨k,l,d⟩ := different i j lt jm
  exact d (recover small (step i j lt jm) tail k l)

end Rule30.DrumEast.Lamp.Bound
