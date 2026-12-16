import Rule30.PentaTollSwiftLimit

/-! An all-time idle orbit at the original control phase. For any
requested wait and common eastern width, some actual later snapshot
extends that prefix and first wakes after the wait. The waking
row can use any right continuation outside a finite interval. -/
namespace Rule30.Penta.Toll.Swift.Idle
set_option Elab.async false
variable {p : Program} {d : Nat} {x y z : Row} {n i j : Nat}

theorem Near.read (r : Repeats p d) (a : Near n y (scene x (d*i)))
    (l : 0<j) (b : length*j+8≤n) :
    receive p y j=receive p x (d*i+j) := by
  rw [receive,receive,show d*i+j-1=j-1+d*i by omega,r.again,timestamp _ _ l,view _ _ _ l,
    a.later _ (by unfold length at *;omega)]

theorem Near.ready (a : Near 8 z y) {q b : Bool} (r : Ready y p j (q,b)) :
    Ready z p j (q,b) := by
  constructor
  · intro i l
    exact (a i (by omega)).trans (r.base _ l)
  intro i l
  exact (r.data i l).trans (a _ (by omega)).symm

theorem silent (r : Repeats p d) (f : ∀n,Dense x p d n y) (j : Nat) :
    receive p y j=false := by
  cases j with
  | zero => simp [receive,contacts]
  | succ j =>
    obtain ⟨i,_,g,s⟩ := f (length*(j+1)+8) (j+2)
    rw [s.read r (by omega) (Nat.le_refl _),g _ (by omega)]

theorem parked (r : Repeats p d) (e : Fits x p) (f : ∀n,Dense x p d n y) (j : Nat) :
    Ready (scene y j) p j (y 5,false) := by
  obtain ⟨i,_,g,s⟩ := f (length*j+8) (j+1)
  have eq : Near 8 (scene y j) (scene x (d*i+j)) := by
    intro z l
    rw [scene,scene,Nat.mul_add,run_add]
    exact s.later _ (by omega)
  have b : y 5=carry p (receive p x) (d*i) := (s 5 (by omega)).trans (e.data _).2
  have h := e.live (d*i+j)
  rw [Ready,pair,unchanged _ _ _ _ (fun _ z => g _ (by omega)),g _ (by omega),←b] at h
  have z : supply p (d*i+j)=supply p j := by rw [Nat.add_comm,r.tape]
  rw [z] at h
  exact eq.ready h

/-- The western program always starts at the same slot. Only a
finite part of the eastern continuation is needed for each trial. -/
def Standby (x : Row) (p : Program) (d : Nat) :=
  ∃y : Row,(∀j,Ready (scene y j) p j (y 5,false)) ∧ (∀j,receive p y j=false) ∧
    ∀w t : Nat,∃i n,t≤d*i ∧ t<n ∧
      ∀z : Row,Near (length*n+8+w) z (scene x (d*i)) →
        Near (8+w) z y ∧ Ready z p 0 (y 5,false) ∧
        (∀j,j<n → receive p z j=false) ∧ receive p z n=true

theorem wakes (f : ∀n,Dense x p d n y)
    (live : ∀t,∃i,t≤i ∧ receive p x i=true) (w t : Nat) :
    ∃i n,t≤d*i ∧ t<n ∧ Near (8+w) y (scene x (d*i)) ∧
      (∀j,j<n → receive p x (d*i+j)=false) ∧ receive p x (d*i+n)=true := by
  obtain ⟨i,l,b,g⟩ := f (8+w) (t+1)
  obtain ⟨k,h,v⟩ := live (d*i)
  obtain ⟨m,s,u,c⟩ := firstHigh k h v
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le s
  have large : t<n := by
    apply Nat.lt_of_not_ge
    intro small
    rw [b _ (by omega)] at u
    contradiction
  exact ⟨i,n,by omega,large,g,fun j r => c _ (by omega) (by omega),u⟩

theorem replay (r : Repeats p d) (l : 0<n)
    (c : ∀j,j<n → receive p x (d*i+j)=false) (u : receive p x (d*i+n)=true)
    {m : Nat} (b : length*n+8≤m) (q : Near m z (scene x (d*i))) :
    (∀j,j<n → receive p z j=false) ∧ receive p z n=true := by
  constructor
  · intro j a
    cases j with
    | zero => simp [receive,contacts]
    | succ j =>
      rw [q.read r (by omega) (by unfold length at *;omega),c _ a]
  rw [q.read r l b,u]

theorem standby (r : Repeats p d) (e : Fits x p)
    (live : ∀t,∃i,t≤i ∧ receive p x i=true)
    (gaps : ∀t n,∃j,t≤j ∧ ∀i,i<n → receive p x (j+i)=false) : Standby x p d := by
  obtain ⟨y,f⟩ := limit (base r e gaps)
  have a := parked r e f
  refine ⟨y,a,silent r f,?_⟩
  intro w t
  obtain ⟨i,n,l,large,g,c,u⟩ := wakes f live w t
  refine ⟨i,n,l,large,?_⟩
  intro z q
  have same : Near (8+w) z y := by
    intro v h
    exact (q v (by omega)).trans (g v h).symm
  have head : Near 8 z y := fun v l => same v (by omega)
  have zero : Ready y p 0 (y 5,false) := by simpa [scene,run] using a 0
  exact ⟨same,head.ready zero,replay r (by omega) c u (by omega) q⟩

end Rule30.Penta.Toll.Swift.Idle
