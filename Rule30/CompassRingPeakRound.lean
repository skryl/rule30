import Rule30.CompassRingPeakBand

/-!
The scale-16 records occur in order. Their launch rows carry
successive original suffixes including the empty one. Every
higher record in the same class occurs at a pure power of 16.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Peak
open HeadPilot (q live)
open Pulse (Word)

def address (w : Word) (j : Nat) :=
  if j≤w.length then launch j (w.drop j) else scale j
def whenAt (w : Word) (j : Nat) := address w j-launch 0 w
def announce (w : Word) (j : Nat) := whenAt w j+scale j

theorem beginAt (w : Word) : launch 0 w=body w+1 := Nat.one_mul _

theorem start (w : Word) : 0<launch 0 w := by rw [beginAt];omega

theorem offset (u v : Word) :
    ∃ d, 0<d ∧ d≤scale u.length ∧ body (u++v)+1=scale u.length*body v+d := by
  induction u with
  | nil =>
    refine ⟨1,by decide,by decide,?_⟩
    rw [List.nil_append,List.length_nil,show scale 0=1 by decide,Nat.one_mul]
  | cons b u ih =>
    obtain ⟨d,lo,hi,e⟩ := ih
    have := digits b (u++v).head?
    rw [List.cons_append,body,List.length_cons,stepScale,
      show scale u.length*16*body v=16*(scale u.length*body v) by ac_rfl]
    exact ⟨16*d+digit b (u++v).head?-15,by omega,by omega,by omega⟩

theorem near (w : Word) (j : Nat) :
    launch 0 w≤address w j ∧ address w j<launch 0 w+scale j := by
  rw [beginAt,address]
  split
  · next h =>
    obtain ⟨d,lo,hi,e⟩ := offset (w.take j) (w.drop j)
    rw [List.take_append_drop] at e
    rw [List.length_take,Nat.min_eq_left h] at e hi
    rw [launch,Nat.mul_succ]
    omega
  · next h =>
    obtain ⟨d,lo,hi,e⟩ := offset w []
    rw [List.append_nil,body] at e
    have a : scale (w.length+1)≤scale j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [stepScale] at a
    omega

theorem atTime (w : Word) (j : Nat) :
    launch 0 w+whenAt w j=address w j := Nat.add_sub_of_le (near w j).1

theorem shortly (w : Word) (j : Nat) :
    whenAt w j<scale j := by
  have := near w j
  rw [whenAt]
  omega

theorem rank (w : Word) (j : Nat) : level (address w j)=4*j := by
  have p := Nat.lt_of_lt_of_le (start w) (near w j).1
  rw [level]
  have e : ∃ m, address w j=2^(4*j)*(2*m+1) := by
    rw [address]
    split
    · have := (shape (w.drop j)).2
      exact ⟨body (w.drop j)/2,by rw [launch,scale,show 2*(body (w.drop j)/2)+1=
        body (w.drop j)+1 by omega]⟩
    exact ⟨0,by rw [scale];simp⟩
  obtain ⟨m,hm⟩ := e
  apply Gray.selected (m:=m)
  rwa [Nat.sub_add_cancel p]

theorem pinned {s t u m : Nat} (a : m∣s+t) (b : m∣s+u) (c : t<m) (d : u<m) :
    t=u := by
  have lo : ∀ x y : Nat, m∣s+x → m∣s+y → y<m → x<y → False := by
    intro x y i j p k
    have z : m∣y-x := by
      rw [show y-x=s+y-(s+x) by omega]
      exact Nat.dvd_sub j i
    have := Nat.le_of_dvd (by omega : 0<y-x) z
    omega
  rcases Nat.lt_trichotomy t u with e|e|e
  · exact False.elim (lo _ _ a b d e)
  · exact e
  exact False.elim (lo _ _ b a c e)

theorem chosen (w : Word) (t u : Nat) :
    selected (code.row w) t u ↔ ∃ j, t=whenAt w j ∧ u=announce w j := by
  rw [encoded,row,band (start w)]
  constructor
  · rintro ⟨j,r,h,rfl⟩
    have a := covers (show 0<launch 0 w+t by have := start w;omega)
    have b := covers (show 0<launch 0 w+whenAt w j by have := start w;omega)
    rw [gap,r] at a
    rw [gap,atTime,rank,←atTime] at b
    have z := pinned a b h (shortly w j)
    exact ⟨j,z,congrArg (·+scale j) z⟩
  rintro ⟨j,rfl,rfl⟩
  exact ⟨j,by rw [atTime,rank],shortly _ _,rfl⟩

theorem pair (w : Word) (j : Nat) :
    Link (code.row w) (whenAt w j) (announce w j) :=
  ((chosen ..).mpr ⟨j,rfl,rfl⟩).1

theorem opening (w : Word) : whenAt w 0=0 := by
  simp [whenAt,address]

theorem ordered (w : Word) {i j : Nat} : whenAt w i<whenAt w j ↔ i<j := by
  have f (i : Nat) : level (launch 0 w+whenAt w i)=4*i := by rw [atTime,rank]
  have g (i j : Nat) (a : whenAt w i<whenAt w j) : i<j := by
    have b := (pair w j).first _ a
    rw [encoded,row,higher (start w),f,f] at b
    omega
  constructor
  · exact g _ _
  intro lt
  rcases Nat.lt_trichotomy (whenAt w i) (whenAt w j) with a|a|a
  · exact a
  · have b := f i
    rw [a,f] at b
    omega
  have := g _ _ a
  omega

theorem delivered (w : Word) (j : Nat) : announce w j≤whenAt w (j+1) := by
  apply Nat.le_of_not_lt
  exact fun h => (pair w j).next _ ((ordered w).mpr (Nat.lt_succ_self j)) h (pair w _).first

end Rule30.Rotor.Front.Pair.Compass.Ring.Peak
