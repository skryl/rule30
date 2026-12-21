import Rule30.GridRevisitMajorityHigherScanReuse

/-!
The full count survives the nonlinear write. At each selected pin the observed change is exactly the change of its memory digit whenever the less significant digits agree.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Lever.Sweep
open Field.Crystal

variable {x y : Tape} {n m i l j r k : Nat} {b : Bool}

structure Ready (x : Tape) (n i : Nat) (b : Bool) : Prop where
  floor : 2≤n
  arrival : live x n i b
  memory : drop x n=load empty

def Same (x : Tape) (n i : Nat) (y : Tape) (m l : Nat) (k : Nat) :=
  ∀r<k,sample x n i (index r)=sample y m l (index r)

theorem cut (x : Tape) (n i j : Nat) :
    sample x n i j=steps (drop (steps x (beginAt i)) (n+11)) (tick j) (2+j) := by
  have t := Repeat.tail (steps x (beginAt i)) (n+11) (tick j) (j%2)
  rw [Nat.add_assoc (n+11),show 2*tick j+j%2=2+j by unfold tick;omega] at t
  rw [sample,steps_add,show ray n j=n+11+(2+j) by unfold ray;omega]
  exact t

theorem compare (h : Ready x n i b) (g : Ready y m l b)
    (e : ∀r<j,Dial.cell source i r=Dial.cell source l r) :
    (sample x n i j ^^ sample y m l j)=(Dial.cell source i j ^^ Dial.cell source l j) := by
  obtain ⟨ex,ax,fx⟩ := seed h.floor h.arrival h.memory
  obtain ⟨ey,ay,fy⟩ := seed g.floor g.arrival g.memory
  have z : ∀r<2+j,drop (steps x (beginAt i)) (n+11) r=
      drop (steps y (beginAt l)) (m+11) r := by
    intro r hr
    match r with
    | 0 => exact ex.trans ey.symm
    | 1 => exact ax.trans ay.symm
    | r+2 =>
      rw [drop,drop,show n+11+(r+2)=n+13+r by omega,show m+11+(r+2)=m+13+r by omega]
      exact (congrFun fx r).trans ((e _ (by omega)).trans (congrFun fy r).symm)
  rw [cut,cut,stay z,←fx,←fy,drop,drop,drop,drop,
    show n+11+(2+j)=n+13+j by omega,show m+11+(2+j)=m+13+j by omega]

theorem lower (r : Nat) (e : i%2^r=l%2^r) :
    ∀j<index r,Dial.cell source i j=Dial.cell source l j := by
  intro j hj
  rw [Dial.reduce source r i j hj,Dial.reduce source r l j hj,e]

theorem pinChange (h : Ready x n i b) (g : Ready y m l b)
    (e : i%2^k=l%2^k) :
    sample x n i (index k)=sample y m l (index k) ↔
    Dial.cell source i (index k)=Dial.cell source l (index k) := by
  have q := compare h g (lower k e)
  exact (by decide : ∀a b c d : Bool,(a ^^ b)=(c ^^ d) → (a=b ↔ c=d)) _ _ _ _ q

theorem read (h : Ready x n i b) (g : Ready y m l b) (k : Nat) :
    Same x n i y m l k ↔ i%2^k=l%2^k := by
  rw [←Dial.decode (p:=source)]
  constructor
  · intro e
    induction k with
    | zero => intro r hr;omega
    | succ k ih =>
      have f := ih (fun r hr => e r (by omega))
      intro r hr
      by_cases t : r=k
      · subst r
        exact (pinChange h g (Dial.decode.mp f)).mp (e k hr)
      exact f r (by omega)
  intro e r hr
  exact (pinChange h g ((Dial.decode (p:=source)).mp (fun j hj => e j (Nat.lt_trans hj hr)))).mpr
    (e r hr)

theorem identifies (h : Ready x n i b) (g : Ready y m l b)
    (hi : i<2^k) (hl : l<2^k) :
    Same x n i y m l k ↔ i=l := by
  rw [read h g,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hl]

theorem growing (h : Ready x n i b) (g : Ready y m (i+2^k) b) :
    Same x n i y m (i+2^k) k ∧ sample y m (i+2^k) (index k)= !sample x n i (index k) := by
  have e : i%2^k=(i+2^k)%2^k := by rw [Nat.add_mod_right]
  have d := compare h g (lower k e)
  unfold index at d
  rw [Dial.flip] at d
  refine ⟨(read h g k).mpr e,?_⟩
  exact (by decide : ∀a b c : Bool,(a ^^ b)=(c ^^ !c) → b= !a) _ _ _ d

end Higher.Lever.Sweep

end Rule30.Grid.Revisit.Majority
