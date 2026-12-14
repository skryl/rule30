import Rule30.TideFront
import Rule30.Locality

/-!
One finite seed between a periodic left side and a blank right side.
The left boundary is always the least departure from the evolving
substrate. A bounded search locates it. The right boundary is the
ordinary rightmost one, followed by six guard blanks.
-/
namespace Rule30.Tide

def seek (x : Row) (t : Nat) (k : Int) : Nat → Int
  | 0 => k
  | n+1 => if x k=substrate t k then seek x t (k+1) n else k

theorem found {x : Row} {t n : Nat} {k j : Int}
    (lo : ∀ m, m<k → x m=substrate t m)
    (l : k≤j) (u : j≤k+↑n) (d : x j ≠ substrate t j) :
    Cut x t (seek x t k n) := by
  induction n generalizing k with
  | zero =>
    have e : k=j := by omega
    subst k
    rw [seek]
    exact ⟨lo,d⟩
  | succ n ih =>
    rw [seek]
    split
    next h =>
      have e : k≠j := by rintro rfl; contradiction
      refine ih ?_ (by omega) (by omega)
      intro m hm
      by_cases b : m=k
      · rw [b,h]
      exact lo _ (by omega)
    next h => exact ⟨lo,h⟩

structure Board where
  x : Row
  left : Int
  right : Int
  bound : left≤right
  west : ∀ k, k<left → x k=substrate 0 k
  top : x right=true
  blank : ∀ k, right<k → x k=false

namespace Board

def install (k : Int) (w : List Bool) : Board where
  x i := if i<k then substrate 0 i
    else if i=k then !substrate 0 k
    else if i≤k+↑w.length then w[(i-k-1).toNat]?.getD false
    else decide (i=k+↑w.length+1)
  left := k
  right := k+↑w.length+1
  bound := by omega
  west j h := by simp [h]
  top := by simp [show ¬k+↑w.length+1<k by omega,show k+↑w.length+1≠k by omega,
    show ¬k+↑w.length+1≤k+↑w.length by omega]
  blank j h := by
    simp [show ¬j<k by omega,show j≠k by omega,show ¬j≤k+↑w.length by omega,
      show j≠k+↑w.length+1 by omega]

theorem data (k : Int) (w : List Bool) (v : Fin w.length) :
    (install k w).x (k+1+↑v.val)=w[v.val] := by
  simp only [install,if_neg (show ¬k+1+↑v.val<k by omega),
    if_neg (show k+1+↑v.val≠k by omega),
    if_pos (show k+1+↑v.val≤k+↑w.length by omega)]
  rw [show (k+1+↑v.val-k-1).toNat=v.val by omega,List.getElem?_eq_getElem v.isLt]
  rfl

variable (s : Board) (t : Nat)

def pos : Int :=
  seek (run s.x t) t (s.left-↑t) ((s.right-s.left).toNat+2*t+6)

def width : Int := s.right+↑t+7-s.pos t

theorem leftSide (j : Int) (l : j<s.left-↑t) :
    run s.x t j=substrate t j := by
  rw [←whole]
  exact light_cone fun i _ u => s.west _ (by omega)

theorem zeroes (i : Int) (u : s.right+↑t<i) : run s.x t i=false := by
  induction t generalizing i with
  | zero => exact s.blank i (by omega)
  | succ t ih =>
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem endBit : run s.x t (s.right+↑t)=true := by
  induction t with
  | zero => simpa [run] using s.top
  | succ t ih =>
    rw [run,step,show s.right+↑(t+1:Nat)-1=s.right+↑t by omega,ih,
      s.zeroes t _ (by omega),s.zeroes t _ (by omega)]
    rfl

theorem cut : Cut (run s.x t) t (s.pos t) := by
  obtain ⟨k,l,u,a⟩ := lit t (s.right+↑t+1)
  have := s.bound
  apply found (j:=k) (s.leftSide t) (by omega) (by omega)
  rw [a,s.zeroes _ _ (by omega)]
  decide

theorem start (k : Int) (w : List Bool) : (install k w).pos 0=k := by
  apply ((install k w).cut 0).unique
  rw [run]
  refine ⟨(install k w).west,?_⟩
  simp [install]

theorem bounds : s.left-↑t ≤ s.pos t ∧ 0 < s.width t := by
  have d := (s.cut t).different
  obtain ⟨k,l,u,a⟩ := lit t (s.right+↑t+1)
  constructor
  · exact Int.le_of_not_gt (fun h => d (s.leftSide t _ h))
  have f : k≥s.pos t := by
    apply Int.le_of_not_gt
    intro b
    have g := (s.cut t).before k b
    rw [a,s.zeroes _ _ (by omega)] at g
    contradiction
  unfold width
  omega

theorem speed : s.pos t-1≤s.pos (t+1) := (s.cut t).speed (s.cut (t+1))

theorem shorter :
    short (run s.x t) t (s.pos t)=true ↔ s.width (t+1)<s.width t := by
  rw [(s.cut t).shortened (s.cut (t+1))]
  unfold width
  omega

private theorem soon (n : Nat) (b : timer (run s.x t) t (s.pos t)≤n) :
    ∃ u, t≤u ∧ u≤t+n ∧ s.width (u+1)<s.width u := by
  induction n generalizing t with
  | zero =>
    refine ⟨t,by omega,by omega,?_⟩
    by_cases h : s.pos (t+1)≤s.pos t+1
    · have := (s.cut t).lower (s.cut (t+1)) h
      omega
    unfold width
    omega
  | succ n ih =>
    by_cases h : s.pos (t+1)≤s.pos t+1
    · have l : timer (run s.x (t+1)) (t+1) (s.pos (t+1)) <
          timer (run s.x t) t (s.pos t) := (s.cut t).lower (s.cut (t+1)) h
      obtain ⟨u,r,e,d⟩ := ih (t+1) (by omega)
      exact ⟨u,by omega,by omega,d⟩
    exact ⟨t,by omega,by omega,by unfold width; omega⟩

theorem losses : ∃ u, t≤u ∧ u≤t+38 ∧ s.width (u+1)<s.width u :=
  s.soon t 38 (limit _ _ _)

def fuel : Nat := (2*s.width t).toNat + cost (phase t (s.pos t))

theorem spent (h : s.pos t≤s.pos (t+1)) : s.fuel (t+1)<s.fuel t := by
  have c := (s.cut t).spent (s.cut (t+1)) h
  have := (s.bounds (t+1)).2
  unfold fuel width at *
  omega

theorem gains :
    ∃ u, t≤u ∧ u≤t+s.fuel t ∧ s.width (u+1)=s.width u+2 := by
  suffices ∀ n, s.fuel t≤n → ∃ u, t≤u ∧ u≤t+n ∧ s.width (u+1)=s.width u+2 from
    this _ (Nat.le_refl _)
  intro n
  induction n generalizing t with
  | zero =>
    intro h
    have b := (s.bounds t).2
    unfold fuel at h
    omega
  | succ n ih =>
    intro b
    by_cases h : s.pos t≤s.pos (t+1)
    · have := s.spent t h
      obtain ⟨u,l,r,d⟩ := ih (t+1) (by omega)
      exact ⟨u,by omega,by omega,d⟩
    have := s.speed t
    exact ⟨t,by omega,by omega,by unfold width; omega⟩

def count : Nat → Nat
  | 0 => 0
  | n+1 => count n + if s.width (n+1)=s.width n+2 then 1 else 0

theorem density : t+s.fuel t ≤ s.fuel 0+20*s.count t := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    rw [count]
    split
    next h =>
      have a : s.fuel (t+1)≤s.fuel t+19 := by
        have := boundedCost (phase (t+1) (s.pos (t+1)))
        unfold fuel
        omega
      omega
    next h =>
      have a := s.spent t (by
        have := s.speed t
        unfold width at h
        omega)
      omega

end Board
end Rule30.Tide
