import Rule30.CompassQueueDiagonal

/-! Two Queue installations on the same program. Equal body residues
suffice to synchronize the entire later moving rows at equal time
residues, irrespective of the ordering of the two body values. A
common input prefix independently fixes the entire eastern history. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Shared
open Rotor.Front.Pair.Compass.Queue
open Ruler (frame)
set_option Elab.async false

variable {u v : List Bool} {k M : Nat}

theorem remainder (a : u.take k=v.take k) : body u%2^k=body v%2^k := by
  by_cases l : k≤u.length
  · have w : (u.take k).length=k := List.length_take_of_le l
    have h (x : List Bool) : body (u.take k++x)%2^k=body (u.take k)%2^k := by
      obtain ⟨s,d⟩ := Nat.pow_dvd_pow 2 (show k≤3*k by omega)
      rw [Rule30.Rotor.Front.Pair.Compass.Queue.append,w,d,Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
    have x := h (u.drop k)
    have y := h (v.drop k)
    rw [List.take_append_drop] at x
    rw [a,List.take_append_drop,←a] at y
    exact x.trans y.symm
  have w : v.length<k := by
    have z := congrArg List.length a
    rw [List.length_take,List.length_take] at z
    omega
  rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)] at a
  rw [a]

private theorem divides {x y m : Nat} (h : x%m=y%m) : m∣y-x := by
  have e := Nat.div_add_mod x m
  have f := Nat.div_add_mod y m
  refine ⟨y/m-x/m,?_⟩
  rw [Nat.mul_sub]
  omega

theorem eastern (p : CTS.Program) (a : u.take k=v.take k) :
    Diagonal.eastern k ((code p).row u)=Diagonal.eastern k ((code p).row v) := by
  have d := remainder a
  rcases Nat.le_total (body u) (body v) with h|h
  · exact Diagonal.common p Diagonal.raw (u:=u) (v:=v)
      (Nat.add_sub_of_le h).symm (divides d)
  exact (Diagonal.common p Diagonal.raw (u:=v) (v:=u)
    (Nat.add_sub_of_le h).symm (divides d.symm)).symm

theorem stamp_mod (p : CTS.Program) (h : body u%M=body v%M) :
    stamp p u%M=stamp p v%M := by
  simp only [stamp,formula,Nat.pow_zero,Nat.one_mul]
  have d : (body u+1)%M=(body v+1)%M := by rw [Nat.add_mod,h,←Nat.add_mod]
  rw [Nat.add_mod,Nat.mul_mod,d,←Nat.mul_mod,←Nat.add_mod]

theorem align (p : CTS.Program) (h : body u%M=body v%M) (N : Nat) :
    ∃ A B : Nat,N≤A ∧ N≤B ∧ A%M=B%M ∧
      ∀i,frame ((code p).row u) (A+i)=frame ((code p).row v) (B+i) := by
  refine ⟨stamp p v+N,stamp p u+N,by omega,by omega,?_,?_⟩
  · rw [Nat.add_mod,←stamp_mod p h,←Nat.add_mod]
  intro i
  rw [encoded,encoded,prepared,prepared,←Ruler.add,←Ruler.add,
    show stamp p u+(stamp p v+N+i)=stamp p v+(stamp p u+N+i) by omega]

theorem coincide (p : CTS.Program) (h : body u%M=body v%M) (a : u.take k=v.take k) (N : Nat) :
    Diagonal.eastern k ((code p).row u)=Diagonal.eastern k ((code p).row v) ∧
    ∃ A B : Nat,N≤A ∧ N≤B ∧ A%M=B%M ∧
      ∀i,frame ((code p).row u) (A+i)=frame ((code p).row v) (B+i) :=
  ⟨eastern p a,align p h N⟩

theorem forward (p : CTS.Program) (h : body u%M=body v%M) (a : u.take k=v.take k)
    (l : body u<body v) :
    Diagonal.eastern k ((code p).row u)=Diagonal.eastern k ((code p).row v) ∧
    ∃D : Nat,0<D ∧ M∣D ∧ frame ((code p).row u) D=(code p).row v :=
  ⟨eastern p a,(panel p).P*(body v-body u),
    Nat.mul_pos ((panel p).e.positive _) (by omega),
    Nat.dvd_mul_left_of_dvd (divides h) _,nested p u v (Nat.le_of_lt l)⟩

theorem tail (p : CTS.Program) (h : body u%M=body v%M) (f : Nat → (Nat → Row) → Prop) :
    (∀n,∃j≥n,f (j%M) (fun i => frame ((code p).row u) (j+i))) ↔
    (∀n,∃j≥n,f (j%M) (fun i => frame ((code p).row v) (j+i))) := by
  have one {x y : List Bool} (r : body x%M=body y%M)
      (g : ∀n,∃j≥n,f (j%M) (fun i => frame ((code p).row x) (j+i))) :
      ∀n,∃j≥n,f (j%M) (fun i => frame ((code p).row y) (j+i)) := by
    intro n
    obtain ⟨A,B,_,l,m,e⟩ := align p r n
    obtain ⟨j,hj,q⟩ := g A
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
    refine ⟨B+d,by omega,?_⟩
    have z : (fun i => frame ((code p).row x) (A+d+i)) =
        (fun i => frame ((code p).row y) (B+d+i)) := by
      funext i
      rw [Nat.add_assoc,e,←Nat.add_assoc]
    rw [Nat.add_mod,m,←Nat.add_mod,z] at q
    exact q
  exact ⟨one h,one h.symm⟩

theorem infinitely_iff (p : CTS.Program) (h : body u%M=body v%M) (_a : u.take k=v.take k)
    (f : Nat → Row → Prop) :
    (∀n,∃j≥n,f (j%M) (frame ((code p).row u) j)) ↔
    (∀n,∃j≥n,f (j%M) (frame ((code p).row v) j)) :=
  tail p h (fun z y => f z (y 0))

end Rule30.DoubleRelay.Bobbin.Track.Shared
