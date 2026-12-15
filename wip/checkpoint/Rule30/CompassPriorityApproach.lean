import Rule30.CompassPriorityClock

/-!
The westbound marker still hides its disturbance at the station
throughout a step that starts at least four sites away. At distance
minus two it forces the first report with no hypothesis on its wake.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Priority
open Packet Plan.Packed Ruler

variable {x : Row} {j : Int} {s t u n a : Nat}

private def keep (n a : Nat) :=
  n - (if a.testBit (n-1) then 1 else 2)

/-- A one at the high endpoint shields the next unknown site. -/
private theorem extend (h : Has x j n a) :
    Has (Rule30.step x) (j+1) (keep n a) (Plan.Packed.update 1 a) := by
  intro i hi
  unfold keep at hi
  have len : i+1<n := by split at hi <;> omega
  have eq := update_bit (L:=1) (i:=i) (j:=0) a
  simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at eq
  rw [eq,Rule30.step,show j+1+↑i-1=j+↑i by omega,
    show j+1+↑i+1=j+↑(i+2) by omega,show j+1+↑i=j+↑(i+1) by omega]
  rw [←h i (by omega),←h (i+1) len]
  by_cases more : i+2<n
  · rw [h (i+2) more]
  have high : a.testBit (i+1)=true := by
    rw [show i+1=n-1 by omega]
    split at hi
    · assumption
    · omega
  simp [localRule,high]

private def base := 0x52f5a547573538d9e2cba19bc297ad2a
private def deck := join 1 90 base Form.left.word

private def track : Nat → Nat × Nat
  | 0 => (115,deck)
  | t+1 =>
    let r := track t
    (keep r.1 r.2,Plan.Packed.update 1 r.2)

private theorem bits : ∀ i : Fin 128,
    base.testBit i.val=stock 0 (↑i.val-90) := by decide +kernel

private theorem referenceRow (h : Lane .left x s j) :
    Has (stock s) (j-90) 128 base := by
  have e := h.1
  change (95+j+11*s)%101=95 at e
  intro i hi
  rw [bits ⟨i,hi⟩,stock,stock]
  apply Compass.bit.same
  dsimp
  omega

private theorem moving (h : Lane .left x s j) (t : Nat) :
    Has (run x t) (j-90+↑t) (track t).1 (track t).2 := by
  induction t with
  | zero =>
    have lo : Has x (j-90) 90 base := by
      intro i hi
      rw [h.early _ (by omega)]
      exact referenceRow h _ (by omega)
    have head : Has x (j-90+↑(90:Nat)) 25 Form.left.word := by
      rw [show j-90+↑(90:Nat)=j by omega]
      intro i hi
      exact (h.2.1.1 i hi).symm
    simp only [Int.natCast_zero,Int.add_zero,run]
    exact lo.append head
  | succ t ih =>
    rw [show j-90+↑(t+1)=j-90+↑t+1 by omega,run]
    exact extend ih

set_option maxRecDepth 4000 in
private theorem check : ∀ u : Fin 41,
    87-u.val≤(track u.val).1 ∧
    agree (87-u.val) (track u.val).2 (Packet.evolve base u.val)=true := by decide +kernel

theorem approach (h : Lane .left (frame x t) t j) (far : 4≤j+↑t) (lt : u<41) :
    run x (t+u) 0=stock (t+u) (-↑(t+u:Nat)) := by
  rw [physical,show -(↑(t+u:Nat):Int)= -↑t-↑u by omega,←reference]
  by_cases f : 41≤j+↑t
  · exact light_cone (fun i _ hi => h.early _ (by omega))
  obtain ⟨n,e⟩ := check ⟨u,lt⟩
  let i := (90-j-↑t-↑u).toNat
  have hi : i<87-u := by unfold i;omega
  have a := (moving h u).replace n e i hi
  have b := (referenceRow h).after u (m:=87-u) (by omega) i hi
  rw [show -(↑t:Int)=j-90+↑u+↑i by unfold i;omega]
  exact a.symm.trans b

private def sample (u : Nat) := (track u).2.testBit (92-u)

set_option maxRecDepth 4000 in
private theorem last :
    (∀ u : Fin 13, 92-u.val<(track u.val).1) ∧
    (∀ u : Fin 10, sample u.val=stock u.val (2-↑u.val)) ∧
    sample 1=true ∧ sample 2=true ∧ sample 3=false ∧ sample 12=false := by decide +kernel

theorem finish (h : Lane .left (frame x t) t j) (close : j+↑t= -2)
    (a : Quiet x t) : First x (t+2) := by
  have read (u : Nat) (lt : u<13) : run x (t+u) 0=sample u := by
    rw [physical,show -(↑t:Int)=j-90+↑u+↑(92-u:Nat) by omega]
    exact (moving h u _ (last.1 ⟨u,lt⟩)).symm
  have ok : Quiet x (t+10) := by
    intro v hi
    by_cases early : v<t
    · exact a v early
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt early)
    have phase := h.1
    change (95+j+11*t)%101=95 at phase
    rw [read u (by omega),last.2.1 ⟨u,by omega⟩,stock,stock]
    apply Compass.bit.same
    dsimp
    omega
  obtain ⟨one,two,three,twelve⟩ := last.2.2
  constructor
  · exact ⟨(read _ (by decide)).trans two,
      (read 3 (by decide)).trans three,(read 12 (by decide)).trans twelve⟩
  intro v hi
  by_cases e : v<t
  · exact ok.early (by omega)
  rcases show v=t ∨ v=t+1 by omega with rfl|e
  · exact fun p => Bool.noConfusion (((read _ (by decide)).trans one).symm.trans p.2.1)
  rw [e]
  exact fun p => Bool.noConfusion (((read 2 (by decide)).trans two).symm.trans p.2.1)

theorem west (h : Lane .left (frame x t) t j) (a : Quiet x t)
    (k : Nat) (d : j+↑t=6*↑k-2) : First x (t+41*k+2) := by
  induction k generalizing t j with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact finish h (by omega) a
  | succ k ih =>
    have q : Quiet x (t+41) := by
      intro v hv
      by_cases lt : v<t
      · exact a v lt
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
      exact approach h (by omega) (by omega)
    have l := (h.left 1).1
    rw [←Ruler.add,show 41*1=41 by rfl] at l
    rw [show t+41*(k+1)+2=t+41+41*k+2 by omega]
    exact ih l q (by omega)

end Rule30.Rotor.Front.Pair.Compass.Priority
