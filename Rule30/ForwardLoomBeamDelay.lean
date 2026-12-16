import Rule30.ForwardLoomBeamStation

/-! An exact delay line from one fixed site to another. Everything
at or west of the writer can even be changed arbitrarily on every
tick. A receiver further east gets the actual writes in order. -/
namespace Rule30.ForwardLoom.Beam

def Free (z : Nat → Row) (j : Int) :=
  ∀t,∀k : Int,j<k → z (t+1) k=step (z t) k

variable {x y : Row} {z : Nat → Row} {w p r t : Nat} {a j : Int}

theorem ordinary (x : Row) (j : Int) : Free (run x) j := fun _ _ _ => rfl

theorem Free.ray (g : Free z j) (t u : Nat) (k : Int) (q : j+↑u≤k) :
    z (t+u) k=run (z t) u k := by
  induction u generalizing k with
  | zero => rfl
  | succ u ih =>
    rw [←Nat.add_assoc,g _ _ (by omega),run,step,step,ih _ (by omega),
      ih _ (by omega),ih _ (by omega)]

theorem Free.clear (g : Free z j) (h : cap (z 0) a) (l : j≤a) (t : Nat) :
    cap (z t) (a+↑t) := by
  intro k b
  have q := g.ray 0 t k (by omega)
  rw [Nat.zero_add] at q
  exact q.trans (h.later _ _ b)

theorem Free.read (g : Free z j) (h : cap (z 0) a) (l : j≤a) (m : Nat)
    (u : a+↑t-j<↑w) :
    z (t+2^w*m) (j+↑(2^w*m:Nat))=z t j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have c := g.clear h l t
    have q := Cascade.prefix_period (z t) (a+(t:Int)) (fun i h => c i h) w (2^w*m) (a+↑t-j) u
    rw [Cascade.frame,Cascade.frame,
      show a+↑t+↑(2^w*m+2^w:Nat)-(a+↑t-j)=j+↑(2^w*m+2^w:Nat) by omega,
      show a+↑t+↑(2^w*m:Nat)-(a+↑t-j)=j+↑(2^w*m:Nat) by omega,
      ←g.ray t _ _ (by omega),←g.ray t _ _ (by omega)] at q
    rw [Nat.mul_succ,q,ih]

theorem Free.station (g : Free z (loc w p j)) (h : cap (z 0) (10-↑(dist w p)))
    (lj : j≤10) (l : ↑t-↑w≤j) (b : r≤p) :
    z (Time w p r+t) (loc w r j)=z t (loc w p j) := by
  have q := g.read h (by unfold loc;omega) (101*(p-r)) (w:=w+11) (t:=t)
    (by unfold loc;omega)
  have eq : 2^(w+11)*(101*(p-r))=Time w p r := by
    rw [Time,dist,space,Nat.mul_comm 101 (2^_),Nat.mul_assoc]
  rw [eq,Nat.add_comm t,show loc w p j+↑(Time w p r)=loc w r j by
    have := total w b;unfold loc;omega] at q
  exact q

theorem Free.last (g : Free z (loc w p j)) (h : cap (z 0) (10-↑(dist w p)))
    (lj : j≤10) (l : ↑t-↑w≤j) :
    z (dist w p+t) j=z t (loc w p j) := by
  have q := g.station h lj l (Nat.zero_le p)
  rwa [Time,Nat.sub_zero,loc,show dist w 0=0 by rfl,Int.natCast_zero,Int.sub_zero] at q

theorem Free.overlap (g : Free z j) (h : cap (z 0) j)
    (u : t<w) (m : Nat) :
    z (t+2^w*m) (j+↑(2^w*m:Nat))=z t j := g.read h (Int.le_refl _) m (by omega)

def write (x : Row) (j : Int) (bits : Nat → Bool) : Nat → Row
  | 0 => fun k => if k=j then bits 0 else x k
  | t+1 => fun k => if k=j then bits (t+1) else step (write x j bits t) k

theorem writes (x : Row) (j : Int) (bits : Nat → Bool) :
    Free (write x j bits) j ∧ ∀t,write x j bits t j=bits t := by
  constructor
  · intro t k l
    simp only [write,if_neg (show k≠j by omega)]
  intro t
  cases t <;> simp [write]

theorem simultaneous (g : cap x j) (bits : Nat → Bool) (w m : Nat) :
    ∀t,t<w → write x j bits (t+2^w*m) (j+↑(2^w*m:Nat))=bits t := by
  obtain ⟨a,b⟩ := writes x j bits
  have h : cap (write x j bits 0) j := by
    intro k l
    simp only [write,if_neg (show k≠j by omega),g _ l]
  intro t l
  exact (a.overlap h l m).trans (b t)

end Rule30.ForwardLoom.Beam
