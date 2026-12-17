import Rule30.BobbinPopsShift

/-! Any persistent quinary translation balances the output exactly. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pops
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 600000

variable {s : State} {f : Stream} {i j h k m n : Nat}

theorem pay.cycle (r d : Digit) (u : d≠0) :
    pay r+pay (r+d)+pay (r+d+d)+pay (r+d+d+d)+pay (r+d+d+d+d)=5 := by
  decide +revert +kernel

theorem pay.shifts (d : Digit) (u : d≠0)
    (e : ∀ i,f (i+m)=f i+d) (k : Nat) :
    total f k+total (fun i => f (m+i)) k+total (fun i => f (2*m+i)) k+
    total (fun i => f (3*m+i)) k+total (fun i => f (4*m+i)) k=5*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [total,total,total,total,total]
    rw [show 4*m+k=3*m+k+m by omega,e,show 3*m+k=2*m+k+m by omega,e,
        show 2*m+k=m+k+m by omega,e,Nat.add_comm m k,e]
    have := pay.cycle (f k) d u
    omega

theorem Period.zero (p : Period f n) (d : Digit)
    (e : ∀ i,f (i+total f n)=f i+d) : d=0 := by
  by_cases u : d=0
  · exact u
  have b := pay.shifts d u e n
  rw [p.mass,p.mass,p.mass,p.mass] at b
  have m : total f n=n := by omega
  have z := e 0
  rw [m,p _] at z
  exact (show ∀ r d : Digit,r=r+d → d=0 by decide +kernel) _ _ z

theorem Streamed.period (g : Streamed s f (s.ones.length+3*n))
    (p : Period f n) (a : 0<n) : Period f (total f n) := by
  intro i
  rw [g.overlap p a,p.zero _ (g.overlap p a)]
  exact (show ∀ r : Digit,r+0=r by decide +kernel) _

end Rule30.ForwardLoom.Bobbin.Fifo.Pops
