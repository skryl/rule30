import Rule30.HiddenTilePhase
import Rule30.HiddenTileRoute

/-!
A half-adder at two fixed sites. A launch produces a pulse in one of
two phases. After crossing any number of intact triples it meets a
second, independently installed hidden label. The Rule 30 update uses
the generated sum to produce the carry.
-/
namespace Rule30.HiddenTile.Phase
open Ruler (frame)
open Station (labels)

def source (d : Int) (a : Bool) : Row := fun i =>
  if i<d-26 then lane false 0 (i-(d-26)) else
  if i<d+156 then (head a).testBit (i-(d-26)).toNat else lane false 0 (i-d)

theorem loaded (d : Int) (a : Bool) : Loaded (source d a) d a := by
  constructor
  · intro i hi
    rw [source,if_pos hi]
  intro k hk
  rw [source,if_neg (by omega),if_pos (by omega),show (d-26+↑k-(d-26)).toNat=k by omega]

def start (n : Nat) : Int := 10*↑(n+2)-8
def port (n : Nat) := lip (start n) n
def time (n : Nat) := transit n+10
def seed (n : Nat) (a b : Bool) : Row := fun i =>
  if i<port n then braid (labels b) 0 (i-port n) else source (start n) a i

variable {n : Nat} {a b : Bool} {x : Row}

def Installed (x : Row) (n : Nat) (a b : Bool) : Prop :=
  (∃ y, Loaded y (start n) a ∧ ∀ i≥port n, x i=y i) ∧
  ∀ i, port n-3≤i → i<port n → x i=braid (labels b) 0 (i-port n)

theorem installed (n : Nat) (a b : Bool) : Installed (seed n a b) n a b := by
  refine ⟨⟨_,loaded _ _,?_⟩,?_⟩
  · intro i hi
    rw [seed,if_neg (by omega)]
  intro i _ hi
  rw [seed,if_pos hi]

theorem Installed.stored (h : Installed x n a b) {t : Nat} (ht : t≤transit n+9) :
    ∀ i, port n-3≤i → i<port n → frame x t i=braid (labels b) t (i-port n) := by
  obtain ⟨⟨y,g,s⟩,f⟩ := h
  induction t with
  | zero => rw [Ruler.origin];exact f
  | succ t ih =>
    have u (i : Int) (lo : port n-3≤i) (hi : i<port n+2) :
        frame x t i=braid (labels b) t (i-port n) := by
      by_cases v : i<port n
      · exact ih (by omega) i lo v
      have e : port n≤i := by omega
      rw [Ruler.same s t _ e,pair g n (by omega) i e hi,braid,labels,
        decide_eq_false (show (i-port n)/26≠ -1 by omega),Bool.and_false]
      rfl
    intro i lo hi
    have w := advance (braid (labels b) 0) t (i-port n)
    rw [idle,idle] at w
    rw [advance,u i lo (by omega),u (i+1) (by omega) (by omega),u (i+2) (by omega) (by omega),
      show i+1-port n=i-port n+1 by omega,show i+2-port n=i-port n+2 by omega,w]

def inputs (a b : Bool) := header a*8 + if b then 6 else 2

theorem Installed.inputs (h : Installed x n a b) :
    Strip (frame x (transit n+9)) (port n-3) 7 (Phase.inputs a b) := by
  intro i hi
  by_cases l : i<3
  · rw [h.stored (by omega) _ (by omega) (by omega),
      show port n-3+↑i-port n=↑i-3 by omega]
    have z : ∀ c d, ∀ j : Fin 3,
        braid (labels d) 9 (↑j.val-3)=(Phase.inputs c d).testBit j.val := by decide +kernel
    simp only [braid,lane,clock,show (transit n+9)%17=9%17 by unfold transit;omega]
    exact z a b ⟨i,l⟩
  obtain ⟨y,g,s⟩ := h.1
  have e : Strip (frame y (transit n+9)) (port n) 4 (header a) := contact g n
  rw [Ruler.same s _ _ (by omega),show port n-3+↑i=port n+↑(i-3) by omega,e _ (by omega)]
  have z : ∀ c d, ∀ j : Fin 4,
      (header c).testBit j.val=(Phase.inputs c d).testBit (j.val+3) := by decide +kernel
  have p := z a b ⟨i-3,by omega⟩
  dsimp only at p
  rwa [show i-3+3=i by omega] at p

theorem place (n : Nat) :
    port n-3+↑(transit n+9)= -2 ∧ port n-3+↑(time n)= -1 := by
  unfold port lip start transit time
  unfold transit
  omega

theorem Installed.receive (h : Installed x n a b) :
    run x (transit n+9) 0=b ∧ run x (transit n+9) 1=a ∧ run x (transit n+9) 2=a := by
  have e (i : Nat) (hi : i<7) := h.inputs i hi
  simp only [frame,show ∀ i : Nat, port n-3+↑i+↑(transit n+9)= -2+↑i
    from fun i => by have := (place n).1;omega] at e
  have f := e 2 (by decide)
  have g := e 3 (by decide)
  have k := e 4 (by decide)
  cases a <;> cases b <;> exact ⟨f,g,k⟩

/-- The ordinary trajectory generates a NOR bit and a sum bit. -/
theorem Installed.intermediate (h : Installed x n a b) :
    run x (time n) (-1)=true ∧ run x (time n) 0=(!(a || b)) ∧
    run x (time n) 1=(a ^^ b) ∧ run x (time n) 2=(!a) := by
  have w := h.inputs.next
  have e (i : Nat) (hi : i<5) := w i hi
  change ∀ i : Nat, i<5 → run x (time n) (port n-3+↑i+↑(time n))=(tick (Phase.inputs a b)).testBit i at e
  simp only [show ∀ i : Nat, port n-3+↑i+↑(time n)= -1+↑i
    from fun i => by have := (place n).2;omega] at e
  have f := e 0 (by decide)
  have g := e 1 (by decide)
  have k := e 2 (by decide)
  have l := e 3 (by decide)
  cases a <;> cases b <;> exact ⟨f,g,k,l⟩

theorem Installed.add (h : Installed x n a b) :
    run x (time n+1) 0=(a && b) ∧ run x (time n+1) 1=(a ^^ b) := by
  obtain ⟨f,g,k,l⟩ := h.intermediate
  change localRule (run x (time n) (-1)) (run x (time n) 0) (run x (time n) 1)=(a && b) ∧
    localRule (run x (time n) 0) (run x (time n) 1) (run x (time n) 2)=(a ^^ b)
  rw [f,g,k,l]
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

/-- In a separate diagnostic row, only the previously generated sum changes. -/
def replace (y : Row) (c : Bool) : Row := fun i => if i=1 then c else y i

theorem Installed.dependence (h : Installed x n a b) (c : Bool) :
    step (replace (run x (time n)) c) 0=((a || b) && !c) := by
  obtain ⟨f,g,_⟩ := h.intermediate
  change localRule (run x (time n) (-1)) (run x (time n) 0) c=_
  rw [f,g]
  cases a <;> cases b <;> cases c <;> rfl

theorem halfAdder (n : Nat) (a b : Bool) :
    run (seed n a b) (68*(n+2)+11) 0=(a && b) ∧
    run (seed n a b) (68*(n+2)+11) 1=(a ^^ b) :=
  (installed n a b).add

end Rule30.HiddenTile.Phase
