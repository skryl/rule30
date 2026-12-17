import Rule30.TrackBrakeSource

/-! At each surviving slot the same twelve physical data positions
carry the current record, with two leading and two trailing zeros on
the eight-bit bank. Cutting a generated high affects a later read. -/
namespace Rule30.TrackBrake
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackKiln (X Y)
set_option Elab.async false

def carrier (x : Row) (d i t : Nat) :=
  (List.range 12).map fun r => (watch x (place d i r) t).1

variable {d k i : Nat} {a : Bool} {w : Word}

theorem carrying (e : w[i]?=some a) (h : k≤2*d+2) :
    carrier (load d w) d i (clock k)=
      if k≤2*depth (d+1) i+1 then Y a else blank 12 := by
  rw [carrier]
  split
  · rename_i t
    rw [←(base a).2]
    apply List.map_congr_left
    intro r u
    rw [data e (List.mem_range.mp u) h]
    simp [record,pulse,t]
  · rename_i t
    unfold blank
    apply List.ext_getElem
    · simp
    intro r l u
    rw [List.getElem_map,List.getElem_range,List.getElem_replicate,
      data e (by simpa using l) h]
    simp [record,pulse,t]

theorem padded (a : Bool) : [false,false]++X a++[false,false]=Y a := by cases a <;> rfl

theorem shared (e : w[i]?=some a) (h : k≤2*d+2) (l : k≤2*depth (d+1) i+1) :
    let x := load d w
    let t := clock k
    carrier x d i t=Y a ∧
    carrier x d i t=if phase k then right x d i t else [false,false]++left x d i t++[false,false] := by
  dsimp only
  rw [carrying e h,if_pos l,(both e h).1,(both e h).2]
  cases z : phase k <;> simp [l]
  cases a <;> rfl

/-- Equivalent source-order formulation of the single-carrier test.
The first calculation is performed for every letter, including one
erased in the next pass. The second applies to a retained letter. -/
theorem reuse (h : k≤d) (e : w[2^k*i]?=some a) :
    let x := load d w
    let j := 2^k*i
    let z := place d j (2+a.toNat)
    let fault (n : Nat) := watch (cut (run x (clock n)) (z-clock n)) (z-clock n) 84
    watch x z (clock (2*k))=(true,true,false) ∧
    watch x z (clock (2*k+1))=(true,false,true) ∧
    fault (2*k)=(false,false,false) ∧
    (i%2=0 →
      watch x z (clock (2*k+2))=(true,true,false) ∧
      fault (2*k+1)=(false,false,false)) ∧
    (i%2=1 → watch x z (clock (2*k+2))=(false,false,false)) := by
  have e₀ : k≤depth (d+1) (2^k*i) := (layer _ _ _ (by omega)).mpr ⟨i,rfl⟩
  have x₀ := intervention (k:=2*k) (d:=d) e (by omega) (by omega)
  rw [show phase (2*k)=false by simp [phase],show phase (2*k+1)=true by simp [phase]] at x₀
  refine ⟨x₀.1,x₀.2.1,x₀.2.2,?_,?_⟩
  · intro p
    have b : k+1≤depth (d+1) (2^k*i) := by
      apply (layer _ _ _ (by omega)).mpr
      exact ⟨i/2,by rw [Nat.pow_succ,Nat.mul_assoc,show 2*(i/2)=i by omega]⟩
    have x₁ := intervention (k:=2*k+1) (d:=d) e (by omega) (by omega)
    rw [show phase (2*k+1+1)=false by unfold phase;rw [decide_eq_false (by omega)]] at x₁
    exact x₁.2
  intro p
  have b : ¬ k+1≤depth (d+1) (2^k*i) := by
    rw [layer _ _ _ (by omega)]
    rintro ⟨j,r⟩
    rw [Nat.pow_succ,Nat.mul_assoc] at r
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) r
    omega
  rw [data e (by cases a <;> decide) (by omega),pulse,decide_eq_false (by omega),Bool.and_false]
  rfl

end Rule30.TrackBrake
