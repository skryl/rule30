import Rule30.PentaTollSwiftWakeStreamReturn

/-!
A high slot regenerated from the actual leading edge has no short
eventual period. The same lower bound holds on every odd grid.
The waiting bound is uniform in the source phase and the grid.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
open Center (Edge)
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {x : Row} {a : Int} {k n d t : Nat}

theorem reduce (v : Mark x) (l : k<n) {s t m q : Nat}
    (e : s+length n*m=t+length n*q) :
    Ruler.frame x s (-↑k)=Ruler.frame x t (-↑k) := by
  have c := restore v n
  rw [←c.repeatAt m s _ (by omega),←c.repeatAt q t _ (by omega),
    show length n*m+s=length n*q+t by omega]

theorem allPhases (v : Mark x) (o : d%2=1) (p lo : Nat)
    (c : ∀ j,lo≤j → j<lo+length (k+1) → read x (d*(j+p)) k=read x (d*j) k)
    (u : Nat) :
    Ruler.frame x (u+p) (-↑k)=Ruler.frame x u (-↑k) := by
  have along (s : Nat) : Ruler.frame x (s+d*p) (-↑k)=Ruler.frame x s (-↑k) := by
    obtain ⟨m,l,b,g⟩ := grid v o (k+1) k s lo
    have z := c _ l b
    rw [frame,frame,Nat.mul_add,show d*m+d*p+k=d*m+k+d*p by omega,Ruler.add,
      g _ (by omega)] at z
    rw [Ruler.add]
    exact (Ruler.same (a:= -↑k) (fun i hi => g i (by omega)) (d*p) (-↑k) (by omega)).symm.trans z
  have walk (m : Nat) : Ruler.frame x (u+d*p*m) (-↑k)=Ruler.frame x u (-↑k) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,along,ih]
  obtain ⟨m,r,q,_,w⟩ := level o (k+1+2) 0 1
  have g : u+p+length (k+1)*(q*p)=u+d*p*m+length (k+1)*(r*p) := by
    rw [length,←Nat.mul_assoc _ q p,←Nat.mul_assoc _ r p,Nat.mul_right_comm d p m]
    have f := congrArg (fun a => a*p) w
    simp only [Nat.add_zero,Nat.add_mul,Nat.one_mul] at f
    omega
  exact (reduce v (by omega) g).trans (walk m)

theorem slow (v : Mark x) (e : Edge x a) (o : d%2=1)
    (g : -(↑k:Int)=a-2*↑(t+1:Nat)) (p lo : Nat) (pos : 0<p) (b : p≤t+1) :
    ∃ j,lo≤j ∧ j<lo+length (k+1) ∧ read x (d*(j+p)) k≠read x (d*j) k := by
  apply Classical.byContradiction
  intro no
  have c (j : Nat) (l : lo≤j) (r : j<lo+length (k+1)) :
      read x (d*(j+p)) k=read x (d*j) k := by
    apply Classical.byContradiction
    exact fun z => no ⟨j,l,r,z⟩
  obtain ⟨a,zero⟩ := high e g
  have f := allPhases v o p lo c (t+1-p)
  rw [Nat.sub_add_cancel b,a,zero _ (by omega)] at f
  contradiction

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
