import Rule30.CompassAxleLower

/-!
The post-scan clock holds 512 end units. A forward leg uses it
to add a constant and the appendant. Two more first returns yield
the desired age and the nominal end in separate walkers.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Axle

def Capture (B : Nat) (x y : Int) (t : Nat) (a b : Int) :=
  ∃ i j k, Back x 512 i ∧ Back (move y (2850+32*↑B) i) 1 j ∧
    Back (move 0 49 i) 49 k ∧ t=i+j+k ∧
    a=move (move 0 49 j) 4606 k ∧ b=move 0 49 k

def Return (P B : Nat) (x y : Int) (t : Nat) (a : Int) :=
  ∃ i j k r s u v, Capture B x y i r s ∧ Raise P r s j u v ∧
    Lower P u v k a ∧ t=i+j+k

def charge (A U Q : Nat) : Int := 32*↑A-32*↑U-2944*↑Q

variable {x y a b c e : Int} {P Q A U E B t u : Nat}

theorem Capture.unique (f : Capture B x y t a b) (g : Capture B x y u c e) :
    t=u ∧ a=c ∧ b=e := by
  obtain ⟨_,_,_,h,i,j,rfl,rfl,rfl⟩ := f
  obtain ⟨_,_,_,h',i',j',rfl,rfl,rfl⟩ := g
  obtain rfl := h.unique h'
  obtain rfl := i.unique i'
  obtain rfl := j.unique j'
  exact ⟨rfl,rfl,rfl⟩

theorem Return.unique (f : Return P B x y t a) (g : Return P B x y u c) :
    t=u ∧ a=c := by
  obtain ⟨_,_,_,_,_,_,_,h,i,j,rfl⟩ := f
  obtain ⟨_,_,_,_,_,_,_,h',i',j',rfl⟩ := g
  obtain ⟨rfl,rfl,rfl⟩ := h.unique h'
  obtain ⟨rfl,rfl,rfl⟩ := i.unique i'
  obtain ⟨rfl,rfl⟩ := j.unique j'
  exact ⟨rfl,rfl⟩

theorem capture (m : A+B*Q=E+U) (l : 4*Q≤E) {V : Nat} (k : Q=8*V) :
    Capture B (512*↑Q) (charge A U Q) (32*E-92*Q) (large (8*E)) (small V) := by
  have i : (B:Int)*↑Q=↑(B*Q) := (Int.natCast_mul ..).symm
  refine ⟨Q,32*E-94*Q,Q,back (by decide) rfl,back (by decide) ?_,
    back (by decide) ?_,?_,?_,?_⟩
  · rw [move,Int.add_mul,Int.mul_assoc 32 _,i,charge]
    omega
  all_goals (try simp only [move,large,small]);omega

theorem cycles (p : 0<P) (m : A+B*Q=E+U) (l : 4*Q≤E) {q n z : Nat}
    (j : Q=8*(8^n*P)) (e : 8^n*(8*E)=8^z*(q*P)) (h : q%2=1) :
    ∃ t, Return P B (512*↑Q) (charge A U Q) t (64*↑(8^z*P)) ∧
      92*Q+t=8*(8^z*(q*P))+8*(8^z*P) := by
  obtain ⟨t,f,r⟩ := raise p n (show 8^n*P≤8*E by omega)
  rw [e] at f
  obtain ⟨u,g,k⟩ := lower p h z P
  exact ⟨_,⟨_,_,_,_,_,_,_,capture m l j,f,g,rfl⟩,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Axle
