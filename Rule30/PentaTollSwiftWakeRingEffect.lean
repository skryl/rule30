import Rule30.PentaTollSwiftWakeRingReset

/-!
After the reset the next separator is still zero in both rows.
The changed source then reverses the subsequent XOR control in
every sufficiently long interval. At each such event the stored
bit at the next level differs either then or at the next tick.
The next separator need not itself be a period doubling.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
open ZeroReturn Carrier
set_option Elab.async false
set_option maxHeartbeats 2050000

variable {x y : Row} {c : State} {s : Nat} {j : Int}

def Operates (x : Row) (t : Nat) (j : Int) :=
  ray x t (j-1)=false ∧ ray x (t+1) j=(ray x t (j-2) ^^ ray x t j)

def Effect (x y : Row) (s : Nat) (j : Int) (u : Nat) :=
  Operates x (s+u) j ∧ Operates y u j ∧
  ray y u (j-2)=(!ray x (s+u) (j-2)) ∧
  ((ray y u j=ray x (s+u) j) ↔ (ray y (u+1) j≠ray x (s+u+1) j))

theorem operates {t : Nat} (h : ray x t (j-1)=false) : Operates x t j := by
  refine ⟨h,?_⟩
  rw [advance,h]
  rfl

theorem effect {u : Nat} (a : Operates x (s+u) j) (b : Operates y u j)
    (g : ray y u (j-2)≠ray x (s+u) (j-2)) : Effect x y s j u := by
  have z : ray y u (j-2)=(!ray x (s+u) (j-2)) :=
    (show ∀ a b : Bool,a≠b → a=(!b) by decide) _ _ g
  refine ⟨a,b,z,?_⟩
  rw [b.2,a.2,z]
  exact (show ∀ a b c : Bool,(a=b) ↔ ((!c ^^ a)≠(c ^^ b)) by decide) _ _ _

theorem Bank.enabled (b : Bank x c) (i : Nat) (h : (b.cell i).tick≤s)
    (a : Source x y s (b.cell i).site) {u : Nat} (l : delay (b.cell i)≤u) :
    let j := ((b.cell i).next x).site
    Operates x (s+u) j ∧ Operates y u j := by
  have p : ((b.cell i).next x).tick≤s+u := by
    unfold delay at l
    unfold State.next
    dsimp
    omega
  have z := (b.exact i).1.next.1
  refine ⟨operates (z _ p),operates ?_⟩
  rw [b.reset i s h a u l _ (by omega)]
  exact z _ (by omega)

theorem Bank.effect (b : Bank x c) (i : Nat) (h : (b.cell i).tick≤s)
    (a : Source x y s (b.cell i).site) (t : Nat) (l : delay (b.cell i)≤t) :
    let j := ((b.cell i).next x).site
    ∃ u,t≤u ∧ u≤t+(b.cell i).len ∧ Effect x y s j u := by
  let j := ((b.cell i).next x).site
  have p : j-1=(b.cell i).site+↑(b.cell i).len := by unfold j State.next;dsimp;omega
  obtain ⟨u,e,v,r⟩ := relay (b.opposite i s h a) (k:=j-1) (by omega) t
  have g : Operates x (s+u) j ∧ Operates y u j := b.enabled i h a (by omega)
  refine ⟨u,e,by omega,Ring.effect g.1 g.2 ?_⟩
  rw [show j-1-1=j-2 by omega] at r
  exact r.resolve_left (fun d => d (g.2.1.trans g.1.1.symm))

theorem Bank.isolated (b : Bank x c) (i : Nat) (h : (b.cell i).tick≤s)
    (t : Nat) (l : delay (b.cell i)≤t) :
    let j := ((b.cell i).next x).site
    let y := invert (ray x s) (b.cell i).site
    ∃ u,t≤u ∧ u≤t+(b.cell i).len ∧ Effect x y s j u :=
  b.effect i h (Ring.isolated _ _ _) t l

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
