import Rule30.CompassDigits

/-!
One short integer gives every input cell needed for a single
round. A forward certificate verifies this integer at six checkpoints.
Each individual ray can then be recovered using left permutivity.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake
open Ruler

set_option exponentiation.threshold 10000
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

variable {x y : Row} {j : Int} {n t u v w : Nat}

theorem fill (h : Packed x j w) (tail : v >>> n=w)
    (agree : LowEq (evolve v t) u n)
    (tr : ∀ i : Nat, i<n → frame x t (j-1-i)=u.testBit (n-1-i)) :
    Packed x (j-n) v := by
  let y := fun k : Int => v.testBit (k-(j-n)).toNat
  have p : Packed y (j-n) v := by
    intro i
    dsimp [y]
    rw [show (j-n+↑i-(j-n)).toNat=i by omega]
  have upper (k : Int) (lo : j≤k) : x k=y k := by
    have e := h (k-j).toNat
    rw [show j+↑(k-j).toNat=k by omega,← tail,Nat.testBit_shiftRight] at e
    rw [e]
    dsimp [y]
    rw [show (k-(j-n)).toNat=n+(k-j).toNat by omega]
  have lower (i : Nat) (hi : i<n) : x (j-1-i)=y (j-1-i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have q (k : Int) (lo : j-1-i<k) : x k=y k := by
        by_cases e : j≤k
        · exact upper _ e
        have s := ih (j-1-k).toNat (by omega) (by omega)
        rwa [show j-1-↑(j-1-k).toNat=k by omega] at s
      have r := Pulse.unique q t
      have a := p.after t (n-1-i)
      rw [show j-↑n+↑(n-1-i:Nat)=j-1-i by omega,agree.read _ (by omega)] at a
      rw [tr i hi,a,Bool.xor_self] at r
      exact (show ∀ u v : Bool, false=(u ^^ v) → u=v by decide) _ _ r
  intro i
  rw [←p]
  by_cases e : i<n
  · have s := lower (n-1-i) (by omega)
    rwa [show j-1-↑(n-1-i:Nat)=j-n+i by omega] at s
  exact upper _ (by omega)

def clean := seed (fun _ => false)

theorem rightWord : Packed clean 0 body := by
  have s : ∀ i : Fin 197, stock 0 i.val=body.testBit i.val := by decide +kernel
  have e := (prepared (fun _ => false)).1
  intro i
  rw [Int.zero_add]
  by_cases lo : i<197
  · exact (e.1 _ (by omega) (show (i:Int)<197 by omega)).trans (s ⟨i,lo⟩)
  by_cases hi : i<202
  · have p := e.2.1 (i-197) (show i-197<5 by omega)
    change clean (197+↑(i-197:Nat))=(17:Nat).testBit (i-197) at p
    rw [show (197:Int)+↑(i-197:Nat)=i by omega] at p
    rw [p]
    have r : ∀ k : Fin 5, (17:Nat).testBit k.val=body.testBit (197+k.val) := by decide +kernel
    rw [r ⟨i-197,by omega⟩]
    congr 1
    simp only
    omega
  rw [clean,seed,if_neg (by omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (show body<2^202 by decide +kernel) (Nat.pow_le_pow_right (by decide)
      (show 202≤i by omega)))]

def part (n : Nat) := (control ||| (body <<< 2634)) >>> (2634-n)

theorem controllerWord : Packed clean (-2634) (part 2634) := by
  have a : Live clean := prepared _
  have h : Packed clean (-658) (part 658) := by
    apply fill (t:=0) (n:=658) (u:=header) (j:=0) rightWord (by decide +kernel) (by decide +kernel)
    intro i hi
    rw [origin]
    exact (a.2 i).trans (header_eq i hi)
  have k : Packed clean (-706) (part 706) := by
    apply fill (t:=953) (n:=48) (u:=reader) h (by decide +kernel) (by decide +kernel)
    intro i hi
    rw [frame,show (-658:Int)-1-i+↑(953:Nat)=295-↑(i+1:Nat) by omega,a.first]
    rw [reader_eq _ _ (by omega),show 48-(i+1)=48-1-i by omega]
  have m : Packed clean (-1644) (part 1644) := by
    apply fill (t:=983) (n:=938) (u:=platform) k (by decide +kernel) (by decide +kernel)
    intro i hi
    rw [frame,show (-706:Int)-1-i+↑(983:Nat)=276-i by omega,a.firstBus]
    exact platform_eq _ i hi
  have r : Packed clean (-1647) (part 1647) := by
    apply fill (t:=1791) (n:=3) (u:=2) m (by decide +kernel) (by decide +kernel)
    intro i hi
    rw [frame,show (-1644:Int)-1-i+↑(1791:Nat)=146-i by omega,a.middle]
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rfl
  have v : Packed clean (-1696) (part 1696) := by
    apply fill (t:=1796) (n:=49) (u:=reader) r (by decide +kernel) (by decide +kernel)
    intro i hi
    rw [frame,show (-1647:Int)-1-i+↑(1796:Nat)=148-i by omega,a.second]
    exact reader_eq _ i hi
  apply fill (t:=1826) (n:=938) (u:=platform) v (by decide +kernel) (by decide +kernel)
  intro i hi
  rw [frame,show (-1696:Int)-1-i+↑(1826:Nat)=129-i by omega,a.secondBus]
  exact platform_eq _ i hi

theorem wire_bits (i : Nat) (hi : i<2634) : wire i=control.testBit (2633-i) := by
  have p := controllerWord (2633-i)
  have a : Live clean := prepared _
  have q : LowEq (part 2634) control 2634 := by decide +kernel
  rwa [show (-2634:Int)+↑(2633-i:Nat)= -1-i by omega,a.2,q.read _ (by omega)] at p

end Rule30.Rotor.Front.Pair.Compass.Port.Wake
