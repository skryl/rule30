import Rule30.DoubleTapeBranchFixed

/-! Compare a live zero outcome with the two neighboring positive
samples. Below their fixed controller, every sufficiently high digit
has a common delay with an equal target and a differing next write.
The positive phase choice is explicit. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler
open Transit.Front (Rays)

private theorem adjacent (x : Nat → Bool) (h : Nat) (e : x h≠x 0) :
    ∃ n<h, x n≠x (n+1) := by
  apply Classical.byContradiction
  intro no
  have same (n : Nat) (hn : n≤h) : x n=x 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have t : x n=x (n+1) := Classical.byContradiction (fun ne => no ⟨n,by omega,ne⟩)
      exact t.symm.trans (ih (by omega))
  exact e (same h (Nat.le_refl _))

/-- An even half-period forces both a pair of different neighbors
and a pair of equal neighbors. Any Boolean trace must break agreement
with one of the two sampled phases inside the same full period. -/
theorem twoPhases (x y : Nat → Bool) (h : Nat) (flip : ∀ n, y (n+2*h)=(!y n)) (p : Nat) :
    ∃ n, p≤n ∧ n<p+4*h ∧ ∃ b : Bool,
      x n=y (n+b.toNat) ∧ x (n+1)≠y (n+1+b.toNat) := by
  apply Classical.byContradiction
  intro no
  have persist (b : Bool) (i : Nat) (hi : p≤i) (start : x i=y (i+b.toNat))
      (j : Nat) (lo : i≤j) (high : j≤p+4*h) : x j=y (j+b.toNat) := by
    induction j with
    | zero => rw [show 0=i by omega];exact start
    | succ j ih =>
      by_cases eq : i=j+1
      · rw [←eq];exact start
      exact Classical.byContradiction fun ne =>
        no ⟨j,by omega,by omega,b,ih (by omega) (by omega),ne⟩
  obtain ⟨r,hr,er⟩ := adjacent (fun k => y (p+k)) (2*h)
    (by change y (p+2*h)≠y p;rw [flip];cases y p <;> decide)
  let i := p+r
  have diff : y i≠y (i+1) := by simpa only [i,Nat.add_assoc] using er
  obtain ⟨k,hk,ek⟩ := adjacent (fun t => y (i+2*t)) h
    (by change y (i+2*h)≠y i;rw [flip];cases y i <;> decide)
  let l := i+2*k
  have far : y l≠y (l+2) := by simpa only [l,Nat.mul_succ,Nat.add_assoc] using ek
  obtain ⟨j,low,high,eq⟩ : ∃ j, i≤j ∧ j<i+2*h ∧ y j=y (j+1) := by
    by_cases a : y l=y (l+1)
    · exact ⟨l,by unfold l;omega,by unfold l;omega,a⟩
    refine ⟨l+1,by unfold l;omega,by unfold l;omega,?_⟩
    exact (show ∀ a b c : Bool, a≠b → a≠c → b=c by decide) _ _ _ a far
  have first : x j=y j := by
    rcases (show ∀ a b c : Bool, b≠c → a=b ∨ a=c by decide) (x i) _ _ diff with e|e
    · exact persist false i (by unfold i;omega) e j low (by unfold i at *;omega)
    exact (persist true i (by unfold i;omega) e j low (by unfold i at *;omega)).trans eq.symm
  have last : y (i+2*h)=y (i+2*h+1) :=
    (persist false j (by unfold i at *;omega) first (i+2*h) (by omega)
      (by unfold i;omega)).symm.trans
    (persist true j (by unfold i at *;omega) (first.trans eq) (i+2*h) (by omega)
      (by unfold i;omega))
  rw [flip,show i+2*h+1=i+1+2*h by omega,flip] at last
  exact diff (Bool.not_inj last)

def epoch (x : Row) (n : Nat) := pulse x (4*n)

theorem epoch.time (x : Row) (n : Nat) :
    epoch x n=frame x (16184+16160*64*n) := by
  rw [epoch,pulse.time,cycle,←add,show 16160*(16*(4*n))+16184=16184+16160*64*n by omega]

theorem epoch.high (v : Bool) (n : Nat) (j : Int) (hj : 180≤j) :
    epoch (twin v) n j=pulse (twin v) 0 j := by
  obtain ⟨a,h⟩ := machine.rays true v false
  have g : Rays (twin v) 16160 a := h
  have e := (twin.ready v).1.position g
  have low : a 6<a 5 := g.lower 5
  rw [epoch.time,pulse.time,Nat.mul_zero,cycle,Nat.mul_zero,Ruler.origin]
  exact g.right 6 16184 n (by omega)

theorem epoch.control (v : Bool) (n : Nat) :
    let row := twin v
    let before := cycle row (16*(4*n))
    let after := cycle row (16*(4*n)+1)
    value before=3 ∧ value after=0 ∧ second before=1+2*v.toNat ∧
    second after=2*v.toNat ∧ epoch row n 182=(!v) ∧ epoch row n 180=false := by
  have h := (twin.ready v).1
  obtain ⟨p,q,_,a,b,_⟩ := h.1.sequence h.2.1 (4*n)
  have init : second (twin v)=1+2*v.toNat := by rw [second,h.1.bits.1,h.1.bits.2];rfl
  rw [a,init] at b
  exact ⟨p,q,a.trans init,b.trans (by cases v <;> decide),
    (epoch.high v n _ (by decide)).trans (twin.first v).1,
    (epoch.high v n _ (by decide)).trans (twin.first v).2⟩

theorem epoch.later (v : Bool) (j : Int) (n m : Nat) :
    epoch (twin v) (n+2^(190-j).toNat*m) j=epoch (twin v) n j := by
  obtain ⟨a,h⟩ := machine.rays true v false
  have g : Rays (twin v) 16160 a := h
  have first := ((twin.ready v).1.1.positions g).1
  have far : a (190-j).toNat<j := by have := g.upper (190-j).toNat;omega
  rw [epoch.time,epoch.time,show 16184+16160*64*(n+2^(190-j).toNat*m)=
    (16184+16160*64*n)+16160*2^(190-j).toNat*(64*m) by
      simp only [Nat.mul_add,←Nat.add_assoc]
      congr 1
      ac_rfl]
  exact g.right _ _ _ far

/-- Compare the zero case at phase n to the positive case at phase
n or n+1. Both positive phases display exactly the same upper
controller, including rays 182 and 180. For every carry index k+7
of the positive orbit there is a common physical site at which an
agreement changes to a disagreement on the next four-block clock.
The selected comparison repeats indefinitely. -/
theorem reach :
    ∃ a, Rays (twin true) 16160 a ∧
      ∀ k p : Nat, let j := a (k+7)
        ∃ n, p≤n ∧ n<p+4*2^k ∧ ∃ b : Bool,
          ∀ l : Nat, let t := n+2^(190-j).toNat*l
            epoch (twin false) t j=epoch (twin true) (t+b.toNat) j ∧
            epoch (twin false) (t+1) j≠epoch (twin true) (t+1+b.toNat) j := by
  obtain ⟨a,h⟩ := machine.rays true true false
  have g : Rays (twin true) 16160 a := h
  refine ⟨a,g,?_⟩
  intro k p
  let j := a (k+7)
  let x := fun n => epoch (twin false) n j
  let y := fun n => epoch (twin true) n j
  have flip (n : Nat) : y (n+2*2^k)=(!y n) := by
    unfold y
    rw [epoch.time,epoch.time,show 16184+16160*64*(n+2*2^k)=
      16184+16160*64*n+16160*2^(k+7) by rw [Nat.pow_add];omega]
    exact g.flip _ _
  obtain ⟨n,lo,hi,b,e,f⟩ := twoPhases x y (2^k) flip p
  refine ⟨n,lo,hi,b,?_⟩
  intro l
  let delay := 2^(190-j).toNat*l
  change epoch (twin false) (n+delay) j=epoch (twin true) (n+delay+b.toNat) j ∧
    epoch (twin false) (n+delay+1) j≠epoch (twin true) (n+delay+1+b.toNat) j
  rw [show n+delay+b.toNat=n+b.toNat+delay by omega,
    show n+delay+1=n+1+delay by omega,
    show n+1+delay+b.toNat=n+1+b.toNat+delay by omega]
  unfold delay
  rw [epoch.later,epoch.later,epoch.later,epoch.later]
  exact ⟨e,f⟩

/-- The three candidate observations start from identical stock
everywhere sufficiently far down the row. -/
theorem epoch.initial (j : Int) (low : j< -2100850) (v b : Bool) :
    epoch (twin v) b.toNat j=stock 24 j := by
  let t := 16184+16160*64*b.toNat
  have bound : t≤1050424 := by unfold t;cases b <;> decide
  have lowStock (i : Int) (hi : i< -2) : twin v i=stock 0 i := by
    rw [twin,machine,clear,if_neg (by omega),if_neg (by omega),paired,if_neg (by omega)]
  have same : frame (twin v) t j=frame (stock 0) t j :=
    light_cone fun i _ high => lowStock i (by omega)
  rw [epoch.time,same,phase,stock,stock]
  apply bit.same
  unfold t
  cases b <;> simp <;> omega

/-- A strictly synchronous test, with no change of initial phase.
A difference in carry position gives a fixed hold/toggle separation
at the larger of the two positions, from every observation time. -/
theorem synchronous {x y : Row} {a b : Nat → Int}
    (g : Rays x 16160 a) (h : Rays y 16160 b)
    (k : Nat) (gap : a k<b k) (t : Nat) :
    frame x (t+16160*2^k) (b k)=frame x t (b k) ∧
    frame y (t+16160*2^k) (b k)=(!frame y t (b k)) :=
  ⟨(g.shift k t).2 _ gap,h.flip k t⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
