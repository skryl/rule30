import Rule30.PentaInputWord

/-! One external pin per interval, with ordinary Rule 30 on the
intervening rows and on every other site. No arrival date or
success decision appears in the recurrence. -/
namespace Rule30.Penta.Slant.Difference.Input
set_option Elab.async false

abbrev Bits := Nat → Bool
structure Plan where
  period : Nat
  index : Nat → Nat
  gap : 136≤period
  right : ∀ i j, i≤j → index i≤index j
  lock : ∀ k,Aligned (period*(k+1)) (index k)

def firstHigh (a : Bits) (n : Nat) := a n=true ∧ ∀j<n,a j=false

namespace Plan
def tick (p : Plan) (k : Nat) := p.period*(k+1)
def site (p : Plan) (k : Nat) := port (p.index k)
def stop (p : Plan) (k : Nat) := date (p.tick k) (p.index k)
def put (p : Plan) (a : Bits) (k : Nat) (x : Row) : Row :=
  fun j => if j=p.site k then a k else x j

def drive (p : Plan) (a : Bits) : Film
  | 0 => ground 0
  | t+1 =>
    let x := step (drive p a t)
    if (t+1)%p.period=0 then p.put a ((t+1)/p.period-1) x else x

variable (p : Plan) {a : Bits} {t n k : Nat}

theorem positive : 0<p.period := Nat.lt_of_lt_of_le (by decide) p.gap

theorem gapFrom (a : n<k) : p.tick n+136≤p.tick k := by
  have l := Nat.mul_le_mul_left p.period (show n+1+1≤k+1 by omega)
  rw [Nat.mul_succ] at l
  have := p.gap
  unfold tick;omega

theorem asTick (h : 0<t) (w : t%p.period=0) : p.tick (t/p.period-1)=t := by
  have e := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero w)
  have d : 0<t/p.period := by
    by_cases g : t/p.period=0
    · rw [g,Nat.mul_zero] at e;omega
    exact Nat.pos_of_ne_zero g
  rw [tick,show t/p.period-1+1=t/p.period by omega]
  exact e

theorem pinAt (a : Bits) (k : Nat) : p.drive a (p.tick k) (p.site k)=a k := by
  have pos := p.gap
  have l : 0<p.tick k := by rw [tick,Nat.mul_succ];omega
  have b : p.tick k%p.period=0 := Nat.mul_mod_right _ _
  have e : p.tick k/p.period-1=k := by
    rw [tick,Nat.mul_div_cancel_left _ p.positive];omega
  generalize p.tick k=u at *
  cases u with
  | zero => omega
  | succ u => rw [drive,if_pos b,e,put,if_pos rfl]

theorem unchanged (h : ∀k,p.tick k≤t → a k=false) : p.drive a t=ground t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [drive,ih (fun i b => h i (by omega)),grounds]
    by_cases b : (t+1)%p.period=0
    · rw [if_pos b]
      let k := (t+1)/p.period-1
      have e : p.tick k=t+1 := p.asTick (by omega) b
      have l : ground (p.tick k) (p.site k)=false := (p.lock k).low
      rw [e] at l
      funext i
      change p.put a k (ground (t+1)) i=_
      rw [put,h _ (Nat.le_of_eq e)]
      split
      · rename_i r;rw [r,l]
      rfl
    rw [if_neg b]

theorem before (h : firstHigh a n) (l : t<p.tick n) : p.drive a t=ground t := by
  apply p.unchanged
  intro i g
  apply h.2
  exact Nat.lt_of_not_ge fun b => by
    have w : p.tick n≤p.tick i := Nat.mul_le_mul_left _ (by omega)
    omega

theorem launch (h : firstHigh a n) : p.drive a (p.tick n)=shot (p.index n) := by
  have l : 0<p.tick n := by rw [tick,Nat.mul_succ];have := p.gap;omega
  have b : p.tick n%p.period=0 := Nat.mul_mod_right _ _
  have e : p.tick n/p.period-1=n := by rw [tick,Nat.mul_div_cancel_left _ p.positive];omega
  have d := p.before h (t:=p.tick n-1) (by omega)
  have g : Aligned (p.tick n) (p.index n) := p.lock _
  generalize p.tick n=u at *
  cases u with
  | zero => omega
  | succ u =>
    rw [show u+1-1=u by omega] at d
    rw [drive,if_pos b,e,d,grounds]
    change p.put a n (ground (u+1))=_
    change (fun j => if j=p.site n then a n else ground (u+1) j)=_
    rw [h.1]
    exact g.high

theorem armed (h : firstHigh a n) : Sent (p.drive a) (p.tick n) (p.index n) := by
  refine ⟨p.lock _,fun t l => ?_,fun j _ => ?_,?_⟩
  · rw [p.before h l];rfl
  · rw [p.launch h]
  intro t i l
  rw [←Nat.add_assoc,drive]
  split
  · rename_i b
    let k := (p.tick n+t+1)/p.period-1
    have eq : p.tick k=p.tick n+t+1 := p.asTick (by omega) b
    have u : n<k := Nat.lt_of_not_ge fun g => by
      have a : p.tick k≤p.tick n := Nat.mul_le_mul_left _ (by omega)
      omega
    have y := p.gapFrom u
    have a := p.right n k (Nat.le_of_lt u)
    have q : i≠p.site k := by unfold site port anchor at *;omega
    exact if_neg q
  rfl

end Plan
end Rule30.Penta.Slant.Difference.Input
