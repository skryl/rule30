import Rule30.PentaTollSwiftWakeProbeWitness

/-!
The same generated bit that controls the three-cell alarm controls
every higher slot repeatedly, on every odd grid. The two ordinary
runs already differ at all depths without any comparison edit.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach.Probe
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {y : Row} {k s n d : Nat}

private def east (x : Row) : Row := fun i => x (i-3)

private theorem moved (x : Row) (t : Nat) (i : Int) :
    run (east x) t (i+3)=run x t i := by
  induction t generalizing i with
  | zero => simp [run,east]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,show i+3-1=i-1+3 by omega,
      show i+3+1=i+1+3 by omega,ih,ih,ih]

private theorem right (v : Rightmost y (run on s) (↑s-↑k)) (l : k≤s+3) :
    Rightmost (east y) (run (row []) (s+3-k+k)) (↑(s+3-k:Nat)) := by
  rw [Nat.sub_add_cancel l,show (↑(s+3-k:Nat):Int)=↑s-↑k+3 by omega,Nat.add_comm s]
  constructor
  · rw [east,Int.add_sub_cancel,←later]
    exact v.1
  intro i a
  rw [east,v.2 _ (by omega),later,Int.sub_add_cancel]

theorem deep (v : Rightmost y (run on s) (↑s-↑k)) (l : k≤s+3)
    (g : k≤n) (o : d%2=1) (lo : Nat) :
    ∃ m,lo≤m ∧ m<lo+length (n+1) ∧
      run on (s+d*m+(n-k)) (↑s-↑k+↑(d*m:Nat))=false ∧
      run y (d*m+(n-k)) (↑s-↑k+↑(d*m:Nat))=true := by
  obtain ⟨m,a,b,u,f⟩ := reaches (mark []) (markerOnly k) g (right v l) d o lo
  have pos : (↑(s+3-k+d*m:Nat):Int)=↑s-↑k+↑(d*m:Nat)+3 := by omega
  rw [read,pos,show s+3-k+d*m+n=3+(s+d*m+(n-k)) by omega,←later] at u
  rw [pos,moved] at f
  exact ⟨m,a,b,u,f⟩

theorem ordinary (d n lo : Nat) (o : d%2=1) :
    ∃ m,lo≤m ∧ m<lo+length (n+1) ∧ read on (d*m) n=false ∧ read off (d*m) n=true := by
  have v : Rightmost off (run on 0) (↑(0:Nat)-↑(0:Nat)) := by
    rw [run,Int.sub_self]
    exact ⟨by decide,fun i l => (difference.2.2 _ (by omega)).symm⟩
  obtain ⟨m,a,b,g,f⟩ := deep (s:=0) (k:=0) (n:=n) v (by decide) (by omega) o lo
  simp only [Nat.zero_add,Nat.sub_zero,Int.sub_self,Int.zero_add] at g f
  exact ⟨m,a,b,g,f⟩

theorem afterFirst (d n lo : Nat) (l : 2≤n) (o : d%2=1) :
    ∃ m,lo≤m ∧ m<lo+length (n+1) ∧
      run on (1+d*m+(n-2)) (-1+↑(d*m:Nat))=false ∧
      run switch (d*m+(n-2)) (-1+↑(d*m:Nat))=true := by
  have v : Rightmost switch (run on 1) (↑(1:Nat)-↑(2:Nat)) := by
    have g := Stream.single (run on 1) (-1)
    rw [show (↑(1:Nat):Int)-↑(2:Nat)= -1 by decide]
    exact ⟨g.1,fun i b => g.2 i (by omega)⟩
  have g := deep (s:=1) (k:=2) v (by decide) l o lo
  rwa [show (↑(1:Nat):Int)-↑(2:Nat)= -1 by decide] at g

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach.Probe
