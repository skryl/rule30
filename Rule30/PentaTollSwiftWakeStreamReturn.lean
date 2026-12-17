import Rule30.PentaTollSwiftWakeStreamGrid

/-!
After a single generated pulse, all the dyadic intervals of
stationary sensitivity recur simultaneously in later batches.
Moreover each successively deeper slot k+2u receives the original
high compared with low in the single-bit comparison, repeatedly
on any odd grid. Different slots may receive it in different batches.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {x : Row} {b j : Int} {k h n d : Nat}

theorem clearAfter (e : Clear x b) (t : Nat) : Clear (run x t) (b+↑t) := by
  intro i l
  have g := (Rotor.Front.Pair.Compass.Pulse.dark e t).2 (i-↑t) (by omega)
  rwa [Ruler.frame,Int.sub_add_cancel] at g

theorem clearFlip (e : Clear x b) (l : j≤b) : Clear (flip x j) b := by
  intro i u
  rw [(single _ _).2 i (by omega),e _ u]

theorem replica (e : Clear x b) (n m t : Nat) (i : Int)
    (l : b-↑(n+2:Nat)≤i-↑t) :
    run x (length n*m+t) (i+↑(length n*m:Nat))=run x t i := by
  have g := (clearPeriod e n).repeatAt m t (i-↑t) l
  rwa [Ruler.frame,Ruler.frame,Int.sub_add_cancel,
    show i-↑t+↑(length n*m+t:Nat)=i+↑(length n*m:Nat) by omega] at g

theorem replicaStation (e : Clear x (j+↑k+3)) (m t : Nat) (l : k+t+1<n) :
    station x (j+↑(length n*m:Nat)) (length n*m+t)=station x j t := by
  rw [station,station,show j+↑(length n*m:Nat)-1=j-1+↑(length n*m:Nat) by omega,
    replica e n m t j (by omega),replica e n m t (j-1) (by omega)]

theorem Pulse.repeated (e : Pulse x j h) (c : Clear x (j+↑k+3))
    (l : k+2*h<n) (m s : Nat) (a : 0<s) (u : s≤h) :
    ∃ v,s≤v ∧ v<2*s ∧
      station x (j+↑(length n*m:Nat)) (length n*m+v)≠
      station (flip x j) (j+↑(length n*m:Nat)) (length n*m+v) := by
  obtain ⟨v,r,b,g⟩ := e.echo s a u
  refine ⟨v,r,b,?_⟩
  rw [replicaStation c m v (by omega),
    replicaStation (clearFlip c (by omega)) m v (by omega)]
  exact g

private theorem align (c : Clear x (j+↑k+3)) {u a b z : Nat}
    (l : k+2*u<n) (g : z+2*u+length n*a=u+length n*b) :
    run x (z+2*u) (j+↑z)=run x u (j-↑u) := by
  rw [←replica c n a (z+2*u) (j+↑z) (by omega),
    ←replica c n b u (j-↑u) (by omega),
    show length n*a+(z+2*u)=length n*b+u by omega,
    show j+↑z+↑(length n*a:Nat)=j-↑u+↑(length n*b:Nat) by omega]

theorem Pulse.outgoing (e : Pulse x j h) (c : Clear x (j+↑k+3))
    (l : k+2*h<n) (o : d%2=1) (u lo : Nat) (v : u≤h) :
    ∃ m,lo≤m ∧ m<lo+length n ∧
      run x (d*m+2*u) (j+↑(d*m:Nat))=true ∧
      run (flip x j) (d*m+2*u) (j+↑(d*m:Nat))=false := by
  obtain ⟨m,a,b,w,f⟩ := level o (n+2) (d*lo+2*u) u
  have g : d*(lo+m)+2*u+length n*a=u+length n*b := by
    rw [Nat.mul_add,length]
    omega
  refine ⟨lo+m,by omega,Nat.add_lt_add_left w _,?_⟩
  rw [align c (by omega) g,align (clearFlip c (j:=j) (by omega)) (by omega) g]
  exact e.west u v

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
