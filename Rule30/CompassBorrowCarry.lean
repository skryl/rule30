import Rule30.CompassBorrowEncoding

/-!
Read the signed second register on its own sequence of moving
rays. Adding 2^i to B complements ray i and protects everything
on its right for every setting of A and all higher digits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Borrow
open Ruler
open Four.Signed (East)

def memory (a : Fin 4) (b : Int) := page (rank ⟨a,b⟩)
def stride (i : Nat) := 4*2^i

theorem different (i : Nat) :
    ∃ k : Nat, k≤7 ∧ page (stride i) (-1-157*↑(stride i)-k)≠
      seed (-1-157*↑(stride i)-k) := by
  obtain ⟨k,l,d⟩ := Switch.different false (i+2)
  have e : 2^(i+2)=stride i := by rw [stride,Nat.pow_add,Nat.mul_comm]
  rw [Switch.delay,e,← Switch.page.pos] at d
  have b := Switch.page.west false ↑(stride i) k
  rw [show Switch.cut ↑(stride i)= -2263-157*↑(stride i) from rfl] at b
  rw [b,show (-2263:Int)-157*↑(stride i)-k= -2263-↑(157*stride i+k:Nat) by omega,
    Switch.seed.west] at d
  have a := page.west ↑(stride i) k
  rw [show cut ↑(stride i)= -1-157*↑(stride i) from rfl] at a
  refine ⟨k,l,?_⟩
  rw [a,show (-1:Int)-157*↑(stride i)-k= -1-↑(157*stride i+k:Nat) by omega,seed.west]
  exact d

def changed (i k : Nat) := page (stride i) (22-k) ^^ seed (22-k)
def bound (i : Nat) := 30+157*stride i
def index (i : Nat) := Odometer.first (changed i) (bound i)
def ray (i : Nat) : Int := 22-index i

theorem index.bound (i : Nat) : index i≤Borrow.bound i := (Odometer.first_spec ..).1

theorem edge (i : Nat) : Rightmost (page (stride i)) seed (ray i) := by
  obtain ⟨_,prior,last⟩ := Odometer.first_spec (changed i) (bound i)
  have e0 (j : Int) (hj : j>ray i) : page (stride i) j=seed j := by
    by_cases hi : 22<j
    · have h := (page.good (stride i)).1
      have a : (locate ↑(stride i)).a=0 := by
        rw [locate,stride]
        apply Fin.ext
        dsimp
        omega
      obtain ⟨k,rfl⟩ : ∃ k : Nat, j=22+↑(k+1:Nat) := ⟨(j-23).toNat,by omega⟩
      rw [h,seed.live,State.port,a]
      cases (locate ↑(stride i)).p
      · rfl
      rw [show (port 0 true).code=(Port.mk false false false).code ^^^ 1 by decide,
        Nat.testBit_xor,show (1:Nat).testBit (k+1)=false from
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1<2^1 by decide)
            (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
    have h := prior (22-j).toNat (by unfold ray index at hj;omega)
    rw [changed,show (22:Int)-↑(22-j).toNat=j by omega] at h
    simpa [Odometer.blank] using h
  refine ⟨?_,e0⟩
  intro eq
  have p : changed i (index i)=false := by
    unfold ray at eq
    simp [changed,eq]
  have l : index i=bound i := last p
  obtain ⟨k,lo,h⟩ := different i
  apply h
  by_cases a : k=7
  · rw [show (-1:Int)-157*↑(stride i)-k=ray i by unfold ray bound at *;omega]
    exact eq
  exact e0 _ (by unfold ray bound at *;omega)

private theorem back {x y : Row} (hx : East x) (hy : East y)
    {t : Nat} {r : Int} (h : Rightmost (frame x t) (frame y t) r) :
    Rightmost x y r := by
  have g := Switch.reverse hx hy t (r:=r+1) (fun j l => h.2 _ (by omega))
  refine ⟨?_,fun _ l => g _ (by omega)⟩
  intro e
  apply h.1
  apply same (a:=r) _ t _ (by omega)
  intro k hk
  by_cases c : k=r
  · rwa [c]
  exact g _ (by omega)

theorem jump (z : Int) (i : Nat) :
    Rightmost (page (z+↑(stride i))) (page z) (ray i) := by
  obtain ⟨m,rfl|rfl⟩ : ∃ m : Nat, z=↑m ∨ z= -↑m := ⟨_,Int.natAbs_eq z⟩
  · rw [Int.add_comm,page.pos,← page.after]
    exact front (edge i) _
  apply back (t:=64*m) (page.east _) (page.east _)
  rw [page.after,page.after,show -(m:Int)+↑(stride i)+↑m=↑(stride i) by omega,
    show -(m:Int)+↑m=0 by omega,page.zero]
  exact edge i

theorem memory.jump (a : Fin 4) (b : Int) (i : Nat) :
    Rightmost (memory a (b+↑(2^i:Nat))) (memory a b) (ray i) := by
  have e := Borrow.jump (rank ⟨a,b+↑(2^i:Nat)⟩) i
  rw [show rank ⟨a,b+↑(2^i:Nat)⟩+↑(stride i)=rank ⟨a,b⟩ by
    unfold stride rank;dsimp;omega] at e
  exact ⟨Ne.symm e.1,fun _ h => (e.2 _ h).symm⟩

theorem grows (i : Nat) : ray (i+1)<ray i := by
  let x := page 0
  let y := page ↑(stride i)
  let z := page ↑(stride (i+1))
  have a : Rightmost y x (ray i) := by simpa only [Int.zero_add] using jump 0 i
  have c : Rightmost z x (ray (i+1)) := by simpa only [Int.zero_add] using jump 0 (i+1)
  have d : Rightmost z y (ray i) := by
    unfold z
    rw [show stride (i+1)=stride i+stride i by
      rw [stride,stride,Nat.pow_succ,Nat.mul_two,Nat.mul_add],Int.natCast_add]
    exact jump ..
  by_cases lt : ray i<ray (i+1)
  · exact False.elim (c.1 ((d.2 _ lt).trans (a.2 _ lt)))
  by_cases eq : ray i=ray (i+1)
  · rw [← eq] at c
    exact False.elim (c.1 ((show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ d.1 a.1))
  omega

theorem far (i : Nat) : ray i≤22-(i:Int) := by
  induction i with
  | zero => unfold ray;omega
  | succ i ih => have := grows i;omega

end Rule30.Rotor.Front.Pair.Compass.Borrow
