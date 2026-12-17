import Rule30.PentaTollSwiftWakeStreamEcho

/-!
Every odd grid visits the phase of any chosen finite eastern part
of the moving row, with a uniform bound on waiting. In particular,
the true first high of any sufficiently deep ray of matching parity
reappears inside later batches with an arbitrarily wide blank margin.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
open Center (Edge)
open Rotor.Front.Pair.Compass.Pulse (dark)
open Rotor.Front.Pair.Compass.DoubleTape (Returns)
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {x : Row} {d k t : Nat} {a : Int}

theorem leftmost (w : List Bool) : ∃ a,Edge (row w) a ∧ a≤3 := by
  have ne : (fun i => row w (-i))≠(fun _ : Int => false) := by
    intro eq
    have v : row w 3=false := by simpa only [Int.neg_neg] using congrFun eq (-3)
    rw [(mark w).2.2.1] at v
    contradiction
  obtain ⟨j,h⟩ := exists_rightmost (r:=↑w.length) ne
    (fun i l => finite w (-i) (.inl (by omega)))
  have b : Edge (row w) (-j) := by
    refine ⟨(show ∀ b : Bool,b≠false → b=true by decide) _ h.1,fun i l => ?_⟩
    have g : row w (- -i)=false := h.2 (-i) (by omega)
    rwa [Int.neg_neg] at g
  refine ⟨-j,b,?_⟩
  by_cases u : 3< -j
  · have v := b.2 3 u
    rw [(mark w).2.2.1] at v
    contradiction
  omega

theorem level (o : d%2=1) (n u t : Nat) :
    ∃ m a b,m<2^n ∧ d*m+u+2^n*a=t+2^n*b := by
  induction n with
  | zero => exact ⟨0,t,u,by decide,by simp;omega⟩
  | succ n ih =>
    obtain ⟨m,a,b,l,e⟩ := ih
    have v : ∃ i z,i<2^(n+1) ∧ d*i+u+2^n*a=t+2^n*z ∧ a%2=z%2 := by
      by_cases h : a%2=b%2
      · exact ⟨m,b,by rw [Nat.pow_succ];omega,e,h⟩
      refine ⟨m+2^n,b+d,by rw [Nat.pow_succ];omega,?_,by omega⟩
      rw [Nat.mul_add,Nat.mul_add (2^n),Nat.mul_comm d (2^n)]
      omega
    obtain ⟨i,z,li,f,bits⟩ := v
    refine ⟨i,(a+a%2)/2,(z+a%2)/2,li,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc (2^n) 2,
      show 2*((a+a%2)/2)=a+a%2 by omega,
      show 2*((z+a%2)/2)=z+a%2 by omega,Nat.mul_add,Nat.mul_add (2^n)]
    omega

theorem grid (e : Mark x) (o : d%2=1) (n k t lo : Nat) :
    ∃ m,lo≤m ∧ m<lo+length n ∧
      ∀ i> -↑n,Ruler.frame x (d*m+k) i=Ruler.frame x t i := by
  obtain ⟨m,a,b,l,v⟩ := level o (n+2) (d*lo+k) t
  refine ⟨lo+m,by omega,Nat.add_lt_add_left l _,fun i u => ?_⟩
  have eq : length n*a+(d*(lo+m)+k)=length n*b+t := by
    rw [Nat.mul_add,length]
    omega
  have h := restore e n
  exact ((h.repeatAt a _ i (by omega)).symm.trans
    ((congrArg (fun s => Ruler.frame x s i) eq).trans (h.repeatAt b _ i (by omega))))

theorem high (e : Edge x a) (p : -(↑k:Int)=a-2*↑(t+1:Nat)) :
    Ruler.frame x (t+1) (-↑k)=true ∧
      ∀ u,u≤t → Ruler.frame x u (-↑k)=false := by
  rw [Ruler.frame,show -(↑k:Int)+↑(t+1:Nat)=a-↑(t+1:Nat) by omega]
  exact ⟨(e.after _).1,fun u l => (e.after u).2 _ (by omega)⟩

theorem repeatPulse (v : Mark x) (e : Edge x a) (o : d%2=1)
    (p : -(↑k:Int)=a-2*↑(t+1:Nat)) (h lo : Nat) :
    ∃ m,lo≤m ∧ m<lo+length (k+2*h+1) ∧
      Pulse (run x (d*m+k)) (↑(d*m:Nat)) h := by
  obtain ⟨m,l,u,g⟩ := grid v o (k+2*h+1) k (t+1) lo
  have y := leading e t h
  let j : Int := ↑(d*m:Nat)
  let b : Int := a-↑(t+1:Nat)
  have f (i : Int) (z : j-2*↑h≤i) :
      run x (d*m+k) i=run x (t+1) (b+(i-j)) := by
    have q := g (i-↑(d*m+k:Nat)) (by unfold j at z;omega)
    rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,
      show i-↑(d*m+k:Nat)+↑(t+1:Nat)=b+(i-j) by unfold b j;omega] at q
    exact q
  refine ⟨m,l,u,?_,?_,fun i c r => ?_⟩
  · rw [f j (by omega),Int.sub_self,Int.add_zero];exact y.1
  · rw [f (j+1) (by omega),show j+1-j=1 by omega];exact y.2.1
  rw [f i c]
  exact y.2.2 _ (by unfold j b;omega) (by unfold j b;omega)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
