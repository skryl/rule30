import Rule30.TwoSixValveTrackSchedule

/-!
A successful request occurs strictly before one full cycle of
the requested target taps elapses from launch. The observation
word length is exact. The uniform one-window bound for binary
antiperiodic signals cannot be reduced without using more
information about the particular signal.
-/
namespace Rule30.Two.Six.Valve.Track
open Arithmetic (Tape)
open Ray.Field (Board Calibrated)

variable {s : Board} {z : Line} {u v : Port} {lag i n t : Nat} {goal : Tape}

theorem Valid.size (h : Valid s u) (l : u.width=i+1) : u.ref.length=2^i := by
  rw [h.2,l,key,window,List.length_ofFn]

theorem First.early (h : Valid s u) (f : Found s (u.width+n) z)
    (y : First (check s z u n goal) (launch u z lag) t) :
    t<launch u z lag+2^(u.width+n) := by
  let b := launch u z lag
  let p := 2^u.width
  let q := (b-u.now-1)/p+1
  let a := u.now+p*q
  have pos : 0<p := Nat.two_pow_pos _
  have ahead : u.now<b := by unfold b launch;omega
  have bounds : b≤a ∧ a<b+p := by
    have m := Nat.div_add_mod (b-u.now-1) p
    have e := Nat.mod_lt (b-u.now-1) pos
    unfold a q
    rw [Nat.mul_succ]
    omega
  obtain ⟨l,g⟩ := h.1.rays.finds u.width a n goal
  let k := Transit.Front.find s.row 1 s.tap u.width a goal n
  have t' : k<2^n := l
  let hit := a+p*k
  have ready : b≤hit := by unfold hit;omega
  have e : check s z u n goal hit=true := by
    rw [h.trial f ready]
    refine ⟨⟨q+k,?_⟩,?_⟩
    · unfold hit a p
      rw [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.mul_add (2^u.width) q k]
    intro j d
    have r := g j d
    simp only [Transit.Front.sample,Nat.one_mul] at r
    exact r
  have d : t≤hit := by
    by_cases x : hit<t
    · exact False.elim (Bool.noConfusion (e.symm.trans (y.2.2 _ ready x)))
    omega
  have a' := Nat.mul_le_mul_left p (show k+1≤2^n by omega)
  rw [Nat.mul_succ] at a'
  rw [Nat.pow_add]
  change t<b+p*2^n
  unfold hit at d
  omega

theorem Move.bound (h : Valid s u) (g : Move s u lag n goal i v) :
    ∃ z, Found s (u.width+n) z ∧ launch u z lag≤v.now ∧ v.now<launch u z lag+2^(u.width+n) := by
  obtain ⟨z,f,t,y,rfl⟩ := g
  exact ⟨_,f,y.1,y.early h f⟩

def blocks (p : Nat) : Tape := fun t => decide ((t/p)%2=1)

theorem blocks_anti (p : Nat) (l : 0<p) : Anti (blocks p) p := by
  intro t
  rw [blocks,blocks,Nat.add_div_right _ l]
  rcases Nat.mod_two_eq_zero_or_one (t/p) with e|e
  · rw [decide_eq_true (by omega),decide_eq_false (by omega)];rfl
  rw [decide_eq_false (by omega),decide_eq_true e];rfl

theorem tight (i q : Nat) (l : q<2^i) :
    Anti (blocks (2^i)) (2^i) ∧
    window (blocks (2^i)) 0 q=window (blocks (2^i)) 1 q ∧ ¬ 2^(i+1) ∣ 1 := by
  refine ⟨blocks_anti _ (Nat.two_pow_pos _),?_,?_⟩
  · unfold window
    congr 1
    funext j
    simp only [blocks,Nat.div_eq_of_lt (show 0+j.val<2^i by omega),
      Nat.div_eq_of_lt (show 1+j.val<2^i by omega)]
  intro d
  have y := Nat.le_of_dvd (by decide) d
  have e := Nat.two_pow_pos i
  rw [Nat.pow_succ] at y
  omega

end Rule30.Two.Six.Valve.Track
