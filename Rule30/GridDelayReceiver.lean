import Rule30.GridDelayAdder

/-!
A small clock below the final pulse can run at a multiple of the
34-tick idle period. The six-cell adder, a nine-cell full adder
and a two-bit modular counter all accept the same contact.
-/
namespace Rule30.Grid.DelayWord.Receiver
open ForwardLoom.Weave
open Adder (Contact)
open HiddenTile (Strip tick)
open Ruler (frame)

def state (n a : Nat) : Nat → Nat
  | 0 => a
  | t+1 => tick (2^n*pair (17+t)+state n a t)%2^n

def place (x : Row) (r : Int) (n a : Nat) : Row := fun i =>
  if r-↑n≤i ∧ i<r then a.testBit (i-(r-↑n)).toNat else x i

theorem outside (x : Row) (r : Int) (n a : Nat) (i : Int) (h : i<r-↑n ∨ r≤i) :
    place x r n a i=x i := by rw [place,if_neg (by omega)]

theorem same (x : Row) (r : Int) (n a t : Nat) (j : Int) (l : r≤j) :
    frame (place x r n a) t j=frame x t j :=
  Ruler.same (fun i e => outside x r n a i (.inr e)) t j l

theorem contact {x : Row} {r : Int} {t : Nat} (h : Contact x r t) (n a : Nat) :
    Contact (place x r n a) r t := by
  constructor
  · intro i l j b
    rw [same _ _ _ _ _ _ (by omega)]
    exact h.1 i l j b
  intro i l
  rw [same _ _ _ _ _ _ (by omega)]
  exact h.2 i l

theorem small {n a : Nat} (s : a<2^n) (t : Nat) : state n a t<2^n := by
  cases t with
  | zero => exact s
  | succ t => rw [state];exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem waiting_pair {x : Row} {r : Int} {t n a : Nat}
    (h : ∀ i<t,Strip (frame x i) r 2 (pair (17+i)))
    (s : a<2^n) (v : Nat) (l : v≤t) :
    Strip (frame (place x r n a) v) (r-↑n) n (state n a v) := by
  induction v with
  | zero =>
    rw [Ruler.origin,state]
    intro i b
    rw [place,if_pos (by omega),show (r-↑n+↑i-(r-↑n)).toNat=i by omega]
  | succ v ih =>
    have b : Strip (frame (place x r n a) v) r 2 (pair (17+v)) := by
      intro i lo
      rw [same _ _ _ _ _ _ (by omega)]
      exact h v (by omega) i lo
    have z := HiddenTile.Pace.join (ih (by omega)) b (small s v)
    exact z.next.trim (by omega) rfl

theorem waiting {x : Row} {r : Int} {t n a : Nat} (h : Contact x r t)
    (s : a<2^n) (v : Nat) (l : v≤t) :
    Strip (frame (place x r n a) v) (r-↑n) n (state n a v) :=
  waiting_pair h.1 s v l

theorem wrapped {n a p : Nat} (pos : 0<p) (q : p%34=0)
    (c : state n a p=a) (v : Nat) : state n a v=state n a (v%p) := by
  have e (t : Nat) : state n a (p+t)=state n a t := by
    induction t with
    | zero => exact c
    | succ t ih =>
      rw [Nat.add_succ,state,state,ih,pair,
        show (17+(p+t))%34=(17+t)%34 by omega]
      rfl
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases l : v<p
    · rw [Nat.mod_eq_of_lt l]
    have f := e (v-p)
    rw [Nat.add_sub_of_le (by omega : p≤v)] at f
    rw [f,ih _ (by omega),Nat.mod_eq_sub_mod (by omega : p≤v)]

def evolved : Nat → Nat → Nat
  | 0, a => a
  | t+1, a => tick (evolved t a)

theorem cone {x : Row} {r : Int} {w a : Nat} (s : Strip x r w a) (t : Nat) :
    Strip (frame x t) r (w-2*t) (evolved t a) := by
  induction t with
  | zero => rw [Ruler.origin,Nat.mul_zero,Nat.sub_zero,evolved];exact s
  | succ t ih =>
    rw [evolved,show w-2*(t+1)=w-2*t-2 by omega]
    exact ih.next

def flip (y : Row) (j : Int) : Row := fun i => if i=j then !(y i) else y i

theorem toggle {x : Row} {r : Int} {w a : Nat} (s : Strip x r w a) (j : Nat) :
    Strip (flip x (r+↑j)) r w (a ^^^ 2^j) := by
  intro i l
  rw [flip,s _ l,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases e : i=j
  · simp [e]
  simp [e,Ne.symm e]
  omega

def bit (x u : Word) (k : Nat) := decide ((Order.score0 x u+k)%2=1)

theorem schedule (x u : Word) (k : Nat) :
    Order.eta x u k%68=19+34*(bit x u k).toNat := by
  unfold bit Order.eta
  by_cases e : (Order.score0 x u+k)%2=1 <;> simp [e] <;> omega

theorem ready (x u : Word) (h : x.length=u.length) (k : Nat) :
    Contact (Order.native x u) (Drift.ray k) (Order.eta x u k) := by
  refine ⟨?_,Order.hot x u h k⟩
  intro t l
  obtain ⟨w,p,d⟩ := Order.time x u h k
  have z := (Order.complete x u h k).idle (Order.native_blank x u _ (Int.le_refl _))
    (t:=t) (by omega)
  rw [w,pair,show (17+offset (program (Order.stage x u k))+t)%34=(17+t)%34 by omega] at z
  exact z

theorem half (x u : Word) (h : x.length=u.length) (k : Nat) (v : Bool) :
    let r := Drift.ray k
    let t := Order.eta x u k
    let y := Adder.place (Order.native x u) r v
    frame y t (r-4)=bit x u k ∧ Adder.Output (frame y (t+7)) r v (bit x u k) :=
  Adder.actual (ready x u h k) v (bit x u k) (schedule x u k)

end Rule30.Grid.DelayWord.Receiver
