import Rule30.PentaTollSwiftWakeReach

/-!
Fix the source once and for all. A single changed bit in the
originally blank part of any finite input affects every higher slot
on every odd grid, repeatedly. The conclusion allows arbitrary other
changes west of the source, including no other change anywhere.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach
set_option Elab.async false
set_option maxHeartbeats 1900000

variable {x y : Row} {j k n d : Nat} {a b : Int}

def Reaches (x : Row) (j k : Nat) (y : Row) (n : Nat) :=
  ∀ d,d%2=1 → ∀ lo,∃ m,lo≤m ∧ m<lo+length (n+1) ∧
    read x (j+d*m) n=false ∧ run y (d*m+(n-k)) (↑(j+d*m:Nat))=true

theorem translated (x : Row) (s t n : Nat) :
    Ruler.frame (run x s) t (↑s-↑n)=Ruler.frame x (s+t) (-↑n) := by
  rw [Ruler.frame,Ruler.frame,run_add,
    show (↑s:Int)-↑n+↑t= -↑n+↑(s+t:Nat) by omega]

theorem localize (x : Row) (j k n z : Nat) (l : k≤n) :
    Ruler.frame x (z+(n-k)) (↑(j+k:Nat)-↑n)=run x (z+(n-k)) (↑(j+z:Nat)) := by
  rw [Ruler.frame,show (↑(j+k:Nat):Int)-↑n+↑(z+(n-k):Nat)=↑(j+z:Nat) by omega]

theorem split (h : Mark x) (e : Blank x k) (l : k≤n)
    (v : Rightmost y (run x (j+k)) j) :
    ∃ t,Ruler.frame (run x (j+k)) t (↑(j+k:Nat)-↑n)=false ∧
      Ruler.frame y t (↑(j+k:Nat)-↑n)=true := by
  let s := j+k
  let m := length (n+1)*(s+1)
  have g : s≤m := by
    have f := Nat.le_mul_of_pos_left (s+1) (show 0<length (n+1) from Nat.two_pow_pos _)
    unfold m
    omega
  let t := m-s
  have a : s+t=m := by unfold t;omega
  have same (q u : Nat) (b : q≤n) :
      Ruler.frame (run x s) (t+u) (↑s-↑q)=Ruler.frame x u (-↑q) := by
    rw [translated,←Nat.add_assoc,a]
    exact (restore h (n+1)).repeatAt (s+1) u _ (by omega)
  have atSource : Ruler.frame (run x s) t (↑j)=false := by
    have f := same k 0 l
    rwa [Nat.add_zero,show (↑s:Int)-↑k=↑j by unfold s;omega,Ruler.origin,e _ (by omega)] at f
  have diff := (Ruler.front v t).1
  rw [atSource] at diff
  have high : Ruler.frame y t (↑j)=true :=
    (show ∀ b : Bool,b≠false → b=true by decide) _ diff
  obtain ⟨u,b,f⟩ := forced y t l high
  refine ⟨t+u,(same n u (by omega)).trans (e.low l _ b),?_⟩
  rw [Int.natCast_add]
  exact f

theorem aligned (e : Clear x b) (n : Nat) (l : b-↑(n+2:Nat)≤a)
    {u v p q : Nat} (g : u+length n*p=v+length n*q) :
    Ruler.frame x u a=Ruler.frame x v a := by
  have f := clearPeriod e n
  rw [←f.repeatAt p u a l,←f.repeatAt q v a l,show length n*p+u=length n*q+v by omega]

theorem reaches (h : Mark x) (e : Blank x k) (l : k≤n)
    (v : Rightmost y (run x (j+k)) j) : Reaches x j k y n := by
  obtain ⟨t,f,g⟩ := split h e l v
  have east := clearAfter h.2.2.2 (j+k)
  have also : Clear y (3+↑(j+k:Nat)) := fun i a => (v.2 i (by omega)).trans (east i a)
  intro d o lo
  obtain ⟨m,p,q,b,z⟩ := level o (n+1+2) (d*lo+(n-k)) t
  have e' : d*(lo+m)+(n-k)+length (n+1)*p=t+length (n+1)*q := by
    rw [Nat.mul_add,length];omega
  have u := (aligned east (n+1) (a:=↑(j+k:Nat)-↑n) (by omega) e').trans f
  have w := (aligned also (n+1) (a:=↑(j+k:Nat)-↑n) (by omega) e').trans g
  rw [localize _ _ _ _ _ l] at w
  rw [localize _ _ _ _ _ l,←run_add,
    show j+k+(d*(lo+m)+(n-k))=j+d*(lo+m)+n by omega] at u
  exact ⟨lo+m,by omega,Nat.add_lt_add_left b _,u,w⟩

theorem isolated (h : Mark x) (e : Blank x k) (j : Nat) :
    ∀ n,k≤n → Reaches x j k (flip (run x (j+k)) j) n := by
  intro n l
  have g := single (run x (j+k)) j
  exact reaches h e l ⟨g.1,fun i b => g.2 i (by omega)⟩

theorem all (j k n : Nat) (l : k≤n) :
    Reaches (row []) j k (flip (run (row []) (j+k)) j) n :=
  isolated (mark []) (markerOnly k) j n l

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach
