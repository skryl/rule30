import Rule30.TraceShiftContact

/-!
Sample one cut per spatial period of a periodic clock. Among pM+1
successive cuts, no list of M names describes all their post-contact
port histories, where p is the clock's temporal period.
-/
namespace Rule30.TraceShift
open Ruler (frame)

def Tiled (y : Row) (p q : Nat) :=
  ∀ (n m : Nat) (i j : Int), n%p=m%p → i%q=j%q → frame y n i=frame y m j

variable {x y : Row} {p q : Nat} {a : Int} {T : Nat → Nat}

theorem Tiled.aligned (c : Tiled y p q) (d t : Nat) :
    Aligned y (q*d) (p*t) := by
  intro n i
  apply c
  · exact Nat.add_mul_mod_self_left _ _ _
  rw [Int.natCast_mul,Int.add_mul_emod_self_left]

theorem advance {i j : Nat} (l : i≤j) (e : i%p=j%p) : j=i+p*(j/p-i/p) := by
  have g := Nat.mod_add_div i p
  have f := Nat.mod_add_div j p
  rw [Nat.mul_sub]
  omega

theorem cut_sum (a : Int) (q : Nat) {i j : Nat} (h : i≤j) :
    cut a q j+↑(q*(j-i):Nat)=cut a q i := by
  have z : q*(j-i)+i*q=j*q := by rw [Nat.mul_comm q,←Nat.add_mul,Nat.sub_add_cancel h]
  unfold cut
  omega

def history (x : Row) (a : Int) (q : Nat) (T : Nat → Nat) (i : Nat) :=
  Wake x (cut a q i) (T i)

theorem apart (c : Tiled y p q) (hq : 0<q) (g : Crosses x y)
    (s : ∀ i, First x y (cut a q i) (T i)) {i j : Nat} (l : i<j) (e : T i%p=T j%p) :
    history x a q T j≠history x a q T i := by
  have z := cut_sum a q (Nat.le_of_lt l)
  have b := (s j).order (s i) (by omega)
  have r := advance b e
  let t := T j/p-T i/p
  have k := distinct (a:=cut a q j) (T:=T i) (c.aligned (j-i) t)
    (Nat.mul_pos hq (by omega)) (s i).positive
    (by rw [z];exact (s i).quiet)
    (by rw [show T i+p*t=T j from r.symm];exact (s j).quiet) (g _)
  rw [z,show T i+p*t=T j from r.symm] at k
  exact k

theorem capacity (c : Tiled y p q) (hp : 0<p) (hq : 0<q) (g : Crosses x y)
    (s : ∀ i, First x y (cut a q i) (T i)) (M : Nat)
    (label : Nat → Nat) (b : ∀ i, label i<M) :
    ∃ i j, i<j ∧ j≤p*M ∧ label i=label j ∧ history x a q T j≠history x a q T i := by
  let code := fun i => T i%p+p*label i
  have f (i : Nat) : code i<p*M := by
    have h := Nat.mul_le_mul_left p (show label i+1≤M from b i)
    rw [Nat.mul_succ] at h
    have := Nat.mod_lt (T i) hp
    unfold code
    omega
  obtain ⟨i,j,l,h,e⟩ := Cascade.duplicate (p*M) code f
  have m := congrArg (fun n => n%p) e
  have d := congrArg (fun n => n/p) e
  simp only [code,Nat.add_mul_mod_self_left,Nat.mod_mod] at m
  simp only [code,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (Nat.mod_lt _ hp),
    Nat.zero_add] at d
  exact ⟨i,j,l,h,d,apart c hq g s l m⟩

end Rule30.TraceShift
