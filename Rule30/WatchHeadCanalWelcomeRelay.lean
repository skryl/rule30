import Rule30.WatchHeadCanalWelcomeAperture

/-! A local pair regenerates every 65 ticks, 19 sites farther west.
The full eastern continuation can be replaced at each stop. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome
open Quick.Seven.Library
open Packet (Has agree)
open Plan.Packed (join)

private def valid (m z : Nat) : Nat → Nat → Nat → List (Nat × Nat) → Bool
  | n,x,t,[] => t==0 && decide (m≤n) && agree m x z
  | n,x,t,(r,k)::rest =>
    decide (r≤t) && Steer.Cone.test n x r k && valid m z k (Packet.evolve x r) (t-r) rest

private theorem sound {x : Row} {j : Int} {n u m z t : Nat} {p : List (Nat × Nat)}
    (h : Has x j n u) (v : valid m z n u t p=true) :
    Has (run x t) (j+↑t) m z := by
  induction p generalizing x j n u t with
  | nil =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at v
    rw [v.1.1]
    simpa [run] using h.replace v.1.2 v.2
  | cons q p ih =>
    obtain ⟨d,k⟩ := q
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
    have e := ih (Steer.Cone.sound h v.1.2) v.2
    rw [←run_add,Int.add_assoc,←Int.natCast_add,Nat.add_sub_of_le v.1.1] at e
    exact e


private theorem certify {x : Row} {j s d z : Int} {n a m b u v r t : Nat}
    {p : List (Nat × Nat)}
    (lower : ∀i<j,x i=Steer.wall (j+s) i)
    (word : Has x j n a)
    (pre : ∀i : Fin 114,u.testBit i.val=Steer.base (↑i.val-114-s))
    (post : ∀i : Fin r,v.testBit i.val=Steer.base (↑i.val-↑r-z))
    (check : valid (r+m) (join 1 r v b) (114+n) (join 1 114 u a) t p=true)
    (l : t≤57) (length : ↑t+↑r=114+d) (shift : (s+25*↑t-d-z)%137=0) :
    (∀i<j+d,run x t i=Steer.wall (j+d+z) i) ∧ Has (run x t) (j+d) m b := by
  have west : Has x (j-114) 114 u := by
    intro i hi
    rw [lower _ (by omega),Steer.wall,show j-114+↑i-(j+s)=↑i-114-s by omega]
    exact pre ⟨i,hi⟩
  rw [show j=j-114+↑(114:Nat) by omega] at word
  obtain ⟨lo,hi⟩ := (sound (west.append word) check).split
  rw [show j-114+↑t+↑r=j+d by omega] at hi
  refine ⟨?_,hi⟩
  intro i h
  by_cases far : i<j-114+↑t
  · have e : run x t i=run (Steer.wall (j+s)) t i :=
      light_cone (fun k _ _ => lower k (by omega))
    rw [e,Steer.run_wall]
    unfold Steer.wall Steer.base
    congr 2
    omega
  let k := (i-(j-114+↑t)).toNat
  have pos : j-114+↑t+↑k=i := by unfold k;omega
  have hk : k<r := by omega
  rw [←pos,←lo k hk,Steer.wall,
    show j-114+↑t+↑k-(j+d+z)=↑k-↑r-z by omega]
  exact post ⟨k,hk⟩

set_option maxRecDepth 22000
set_option maxHeartbeats 21000000
set_option Elab.async false

variable {x : Row} {j : Int}

theorem Hit.packet (h : Hit x j) : Steer.Present (run x 57) (j-16) false := by
  have v := certify (d:=-16) (z:=0) (r:=41) (m:=4) (b:=8) (t:=57)
    (u:=0x97e473f81f4e0610b9859cc76673) (v:=0x616731d99c)
    (p:=[(2,114),(9,104),(10,92),(4,88),(11,74),(2,72),(13,54),(6,46)])
    h.lower h.flag (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)
  rw [show j+ -16=j-16 by omega,Int.add_zero] at v
  exact ⟨v.1,v.2⟩

theorem strip (h : Steer.Present x j false) : Hit (run x 8) (j-3) := by
  have w : ∀i<j,x i=Steer.wall (j+0) i := by rw [Int.add_zero];exact h.below
  have v := certify (d:=-3) (z:=66) (r:=103) (m:=2) (b:=2) (t:=8)
    (u:=0xc2ce63b339da4ee725f91cfe07d3) (v:=0x12fc8e7f03e9c0c21730b398ec)
    (p:=[(2,116),(6,108)])
    w h.window (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)
  rw [show j+ -3=j-3 by omega] at v
  exact ⟨v.1,v.2⟩

theorem Hit.next (h : Hit x j) : Hit (run x 65) (j-19) := by
  rw [show 65=57+8 by decide,run_add,show j-19=j-16-3 by omega]
  exact strip h.packet

theorem Hit.repeat (h : Hit x j) (n : Nat) : Hit (run x (65*n)) (j-19*↑n) := by
  induction n with
  | zero => simpa [run] using h
  | succ n ih =>
    rw [Nat.mul_succ,run_add,show j-19*↑(n+1:Nat)=j-19*↑n-19 by omega]
    exact ih.next

theorem Hit.restore (h : Hit x j) {y : Row} (same : ∀i≤j+1,y i=x i) :
    Hit (run y 65) (j-19) := by
  apply Hit.next
  constructor
  · exact fun i l => (same _ (by omega)).trans (h.lower _ l)
  intro i hi
  rw [same _ (by omega)]
  exact h.flag _ hi

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome
