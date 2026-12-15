import Rule30.HiddenTileSweepStage

/-! The inverse history in the actual spacetime diagram.
After the last shared clock tick a site can still be read from the
history if its whole earlier light cone stays below the interface. -/
namespace Rule30.HiddenTile.Sweep
open Restart (rewind ladder under)
open Ruler (frame)
open Curtain.Stream (undo)

def view (c : Nat → Nat) (z : Row) (t n : Nat) :=
  rewind c t n (fun j => z (-↑j-1))

theorem trace {c : Nat → Nat} {x z : Row} {u T : Nat}
    (a : ∀ i, i< -(↑T:Int) → x i=under c 0 T z i)
    (h : ∀ r, r<u → Strip (frame x r) (-↑T) 2 (c r))
    (t n : Nat) (e : t+n=T) (j : Nat) (l : 2*t≤2*u+j) :
    frame x t (-↑T-↑j-1)=view c z t n j := by
  induction t generalizing n j with
  | zero =>
    rw [Ruler.origin,a _ (by omega),under,show (0-(↑T:Int)-(-↑T-↑j-1)-1).toNat=j by omega,
      show n=T by omega]
    simp only [view,Int.zero_sub]
  | succ t ih =>
    have b : t+(n+1)=T := by omega
    by_cases early : t<u
    · have f : ∀ i : Nat, frame x t (-↑T-↑i-1)=(ladder (c t) (view c z (t+1) n) (i+1)).1 :=
        fun i => ih _ b _ (by omega)
      exact Restart.recover (h _ early) f _
    let v := j-2
    rw [HiddenTile.advance,ih (n+1) b j (by omega),
      show -(↑T:Int)-↑j-1+1= -↑T-↑(v+1)-1 by unfold v;omega,
      show -(↑T:Int)-↑j-1+2= -↑T-↑v-1 by unfold v;omega,
      ih (n+1) b (v+1) (by unfold v;omega),ih (n+1) b v (by unfold v;omega),
      show j=v+2 by unfold v;omega]
    exact undo (c t) (view c z (t+1) n) v

def Across (c : Nat → Nat) (y : Row) (t n m p : Nat) :=
  ∀ i : Nat, i<m → view c y t n i=p.testBit (m-i-1)

theorem previous {p q m t n : Nat} {c : Nat → Nat} {y : Row}
    (a : Across c y (t+1) n m (tick q))
    (b : q%2^m=p%2^m) (h : (q >>> m)%4=c t%4) :
    Across c y t (n+1) m p := by
  have g (i : Nat) (hi : i≤m) : ladder (c t) (view c y (t+1) n) i=
      (q.testBit (m-i),q.testBit (m-i+1)) := by
    induction i with
    | zero =>
      have z (j : Nat) (hj : j<2) : q.testBit (m+j)=(c t).testBit j := by
        have f := congrArg (fun v => Nat.testBit v j) h
        dsimp only at f
        rw [show (4:Nat)=2^2 by decide,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
          Nat.testBit_shiftRight,decide_eq_true hj,Bool.true_and,Bool.true_and] at f
        exact f
      rw [ladder,Nat.sub_zero,z 1 (by decide)]
      exact congrArg (fun v => (v,(c t).testBit 1)) (z 0 (by decide)).symm
    | succ i ih =>
      rw [ladder,ih (by omega),a _ (by omega),tick_bit,
        show m-i-1+1=m-i by omega,show m-i-1+2=m-i+1 by omega,
        show m-(i+1)=m-i-1 by omega,show m-i-1+1=m-i by omega]
      simp [Station.prepend,localRule]
  intro i hi
  change (ladder (c t) (view c y (t+1) n) (i+1)).1=_
  rw [g _ (by omega),show m-(i+1)=m-i-1 by omega]
  have f := congrArg (fun v => Nat.testBit v (m-i-1)) b
  dsimp only at f
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
    decide_eq_true (by omega : m-i-1<m),Bool.true_and,Bool.true_and] at f
  exact f

end Rule30.HiddenTile.Sweep
