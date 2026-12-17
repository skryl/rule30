import Rule30.PentaTollSwiftWakeBell

/-!
Every certified width of a growing clock is its actual least
eventual period if the first word has least period equal to its
width. Any period of the next ray propagates back through the zero
separator, so it must be a multiple of the old width. A complement
after the old width excludes all its odd multiples.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
open Carrier (ray advance)
open ZeroReturn
set_option Elab.async false
set_option maxHeartbeats 2300000

def Repeats (x : Row) (j : Int) (s p : Nat) :=
  ∀ t,s≤t → ray x (t+p) j=ray x t j
def Exact (x : Row) (u : State) :=
  u.Ready x ∧ ∀ p t,Repeats x u.site t p → u.width ∣ p
def clock (j : Int) (s : Nat) : State := ⟨j,s,5,by decide,lane 5 24⟩

variable {x : Row} {i j : Int} {s p t : Nat} {u : State}

theorem Repeats.back (a : Repeats x i s p) (b : Repeats x (i-1) s p) :
    Repeats x (i-2) s p := by
  intro t l
  have z := a (t+1) (by omega)
  rw [show t+1+p=t+p+1 by omega,advance,advance,a t l,b t l] at z
  simpa [localRule] using z

theorem Repeats.west (a : Repeats x i s p) (b : Repeats x (i-1) s p) (l : j≤i) :
    Repeats x j s p := by
  have retreat (n : Nat) : Repeats x (i-↑n) s p ∧ Repeats x (i-↑n-1) s p := by
    induction n with
    | zero => simpa using And.intro a b
    | succ n ih =>
      rw [show i-↑(n+1:Nat)=i-↑n-1 by omega,show i-↑n-1-1=i-↑n-2 by omega]
      exact ⟨ih.2,ih.1.back ih.2⟩
  have g := (retreat (i-j).toNat).1
  rwa [show i-↑(i-j).toNat=j by omega] at g

theorem repeats (h : u.Ready x) : Repeats x u.site u.tick u.width := by
  intro t l
  rw [h.2 _ (by omega),h.2 _ l]
  exact u.word.period t

theorem transfer (h : u.Ready x) (v : Repeats x (u.next x).site t p) :
    Repeats x u.site (t+(u.next x).tick) p := by
  have a : Repeats x (u.next x).site (t+(u.next x).tick) p :=
    fun _ l => v _ (by omega)
  have b : Repeats x ((u.next x).site-1) (t+(u.next x).tick) p := by
    intro j l
    rw [h.next.1 _ (by omega),h.next.1 _ (by omega)]
    rfl
  exact a.west b (by unfold State.next;dsimp;omega)

theorem complement (h : u.Ready x) (g : parity u.output=true)
    (l : (u.next x).tick≤t) :
    ray x (t+u.width) (u.next x).site=(!ray x t (u.next x).site) := by
  have v := (event u.positive u.word h).2.2.2 t l
  change parity (scatter u.positive u.word)=true at g
  rw [g,Bool.xor_true] at v
  exact v

theorem odd (h : u.Ready x) (g : parity u.output=true)
    (l : (u.next x).tick≤t) (m : Nat) :
    ray x (t+u.width*(2*m+1)) (u.next x).site=(!ray x t (u.next x).site) := by
  induction m with
  | zero => simpa using complement h g l
  | succ m ih =>
    rw [show 2*(m+1)+1=2*m+1+1+1 by omega,Nat.mul_succ,Nat.mul_succ,
      ←Nat.add_assoc,←Nat.add_assoc,complement h g (by omega),complement h g (by omega),
      Bool.not_not]
    exact ih

theorem Exact.next (h : Exact x u) : Exact x (u.next x) := by
  refine ⟨h.1.next,fun p t v => ?_⟩
  obtain ⟨m,a⟩ := h.2 p _ (transfer h.1 v)
  have w : (u.next x).width=if parity u.output then u.width+u.width else u.width := rfl
  rw [w]
  split
  next g =>
    by_cases z : m%2=0
    · refine ⟨m/2,?_⟩
      rw [←Nat.mul_two,Nat.mul_assoc,show 2*(m/2)=m by omega,a]
    have r := v (t+(u.next x).tick) (by omega)
    rw [a,show m=2*(m/2)+1 by omega,odd h.1 g (by omega)] at r
    simp at r
  exact ⟨m,a⟩

theorem Exact.round (h : Exact x u) (k : Nat) : Exact x (u.rounds x k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.next

theorem five (h : (clock j s).Ready x) : Exact x (clock j s) := by
  refine ⟨h,fun p t r => ?_⟩
  have b : Phase x j s (lane 5 24) := h.2
  have q (a : Nat) :
      (24:Nat).testBit ((a+p)%5)=(24:Nat).testBit (a%5) := by
    have g := r (5*(s+t)+a) (by omega)
    change ray x (5*(s+t)+a+p) j=ray x (5*(s+t)+a) j at g
    rw [b _ (by omega),b _ (by omega),lane] at g
    simp only at g
    rwa [show (5*(s+t)+a+p)%5=(a+p)%5 by omega,show (5*(s+t)+a)%5=a%5 by omega] at g
  have a := q 3
  have v := q 4
  have z : p%5=0 := by
    have check : ∀ k : Fin 5,
        (24:Nat).testBit ((3+k.val)%5)=(24:Nat).testBit (3%5) →
        (24:Nat).testBit ((4+k.val)%5)=(24:Nat).testBit (4%5) → k.val=0 := by
      decide +kernel
    exact check ⟨p%5,by omega⟩ (by rwa [show (3+(⟨p%5,by omega⟩ : Fin 5).val)%5=(3+p)%5 by dsimp;omega])
      (by rwa [show (4+(⟨p%5,by omega⟩ : Fin 5).val)%5=(4+p)%5 by dsimp;omega])
  exact Nat.dvd_of_mod_eq_zero z

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
